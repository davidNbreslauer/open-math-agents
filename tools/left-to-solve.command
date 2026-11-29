#!/bin/bash
# Install: bash left-to-solve.command
# Remove:  bash left-to-solve.command uninstall
# The login item reads checked drafts on your fork and uses your local gh login.
set -euo pipefail
umask 077

owner=davidNbreslauer
fork="$owner/open-math-agents"
upstream=lefttosolve2/open-math-agents
label=org.lefttosolve.submit
support="$HOME/Library/Application Support/Left to Solve"
plist="$HOME/Library/LaunchAgents/$label.plist"
mode=${1:-install}
gh_bin=${2:-}
export PATH="/opt/homebrew/bin:/usr/local/bin:$PATH" GH_PROMPT_DISABLED=1 GH_NO_UPDATE_NOTIFIER=1

api() { "$gh_bin" api --hostname github.com "$@"; }

check_login() {
  if [[ -z "$gh_bin" ]]; then gh_bin=$(command -v gh) || { echo 'GitHub CLI (gh) is required.' >&2; return 1; }; fi
  local login
  login=$(api user --jq .login) || return 1
  [[ "$login" == "$owner" ]] || { echo "The active GitHub account is $login. Expected $owner." >&2; return 1; }
}

check_submission_access() {
  # An empty JSON object cannot create a PR: GitHub requires a head and base.
  local response status
  response=$(api --include -X POST "repos/$upstream/pulls" --input - <<< '{}' 2>/dev/null) || true
  status=${response%%$'\n'*}
  case "$status" in
    *" 422 "*) echo "GitHub reached PR validation for your CLI login." ;;
    *" 401 "*|*" 403 "*) echo "GitHub denied the PR permission check. Review 'gh auth status' on this Mac." >&2 ;;
    *) echo "Upstream write access will be confirmed on the first new submission." >&2 ;;
  esac
}

upstream_pr() {
  api -X GET "repos/$upstream/pulls" -f state=all -f base=main -f "head=$owner:$1" \
    --jq '.[0] | select(. != null) | [.html_url,.head.sha,.user.login,.state] | @tsv'
}

publish_draft() {
  local number=$1 branch=$2 sha=$3 title=$4 body marker path existing url actual author state tip active
  [[ "$number" =~ ^[0-9]+$ && "$sha" =~ ^[0-9a-f]{40}$ && "$branch" =~ ^oma/[A-Za-z0-9._-]+$ ]] || return 0
  [[ "$title" =~ ^[A-Za-z0-9_.\'-]+$ ]] || return 0
  body=$(api "repos/$fork/pulls/$number" --jq '.body // ""') || return 1
  marker="<!-- left-to-solve-ready:$sha -->"
  [[ "${body%%$'\n'*}" == "$marker" ]] || return 0
  body=${body#*"$marker"}
  if ! grep -Eq '^Lease: [a-zA-Z0-9._-]+$' <<< "$body" ||
     ! grep -Eq '^Agent: codex$' <<< "$body" ||
     ! grep -Eq '^Model: [a-zA-Z0-9._-]+$' <<< "$body"; then
    echo "Draft #$number needs project attribution fields." >&2; return 1
  fi

  existing=$(upstream_pr "$branch") || return 1
  if [[ -z "$existing" ]]; then
    # Check the actual upstream diff. Never run a file from a submission.
    path=$(api "repos/$upstream/compare/main...$owner:$branch" \
      --jq 'if (.files | length) == 1 then .files[0] | select(.status == "added" or .status == "modified") | .filename else empty end') || return 1
    case "$path" in
      "proofs/$title.lean"|"reductions/$title.lean"|"statements/$title.lean") ;;
      *) echo "Draft #$number does not match its one-file upstream diff." >&2; return 1 ;;
    esac
    tip=$(api "repos/$fork/branches/$branch" --jq '.commit.sha') || return 1
    [[ "$tip" == "$sha" ]] || return 0
    active=$(api "repos/$fork/pulls/$number" --jq 'select(.state == "open" and .draft == true) | .head.sha') || return 1
    [[ "$active" == "$sha" ]] || return 0
    if [[ "$mode" == check ]]; then echo "Ready to submit draft #$number ($title)."; return 0; fi
    # A race or a lost response may mean the PR already exists. Always re-read.
    api -X POST "repos/$upstream/pulls" -f "head=$owner:$branch" -f base=main \
      -f "title=$title" -f "body=$body" --jq '.html_url' || true
    existing=$(upstream_pr "$branch") || return 1
    [[ -n "$existing" ]] || { echo "GitHub did not confirm a PR for draft #$number. It will retry." >&2; return 1; }
  fi
  IFS=$'\t' read -r url actual author state <<< "$existing"
  if [[ "$actual" != "$sha" || "$author" != "$owner" ]]; then
    echo "Existing upstream PR has a different head or author; leaving draft #$number open." >&2; return 1
  fi
  echo "Confirmed $url ($state)"
  if [[ "$mode" != check ]]; then
    # Only the marked staging draft on the personal fork is closed.
    active=$(api "repos/$fork/pulls/$number" --jq 'select(.state == "open" and .draft == true) | .head.sha') || return 1
    [[ "$active" == "$sha" ]] || return 0
    api -X PATCH "repos/$fork/pulls/$number" -f state=closed --jq '.state' >/dev/null || return 1
  fi
}

scan_queue() {
  local drafts number branch sha title failed=0
  drafts=$(api --paginate -X GET "repos/$fork/pulls" -f state=open -f base=main -f per_page=100 \
    --jq '.[] | select(.draft == true and .user.login == "davidNbreslauer" and .head.repo.full_name == "davidNbreslauer/open-math-agents")
      | select((.body // "") | startswith("<!-- left-to-solve-ready:")) | [.number,.head.ref,.head.sha,.title] | @tsv') || return 1
  if [[ -z "$drafts" ]]; then [[ "$mode" != check ]] || echo "No verified drafts waiting."; return 0; fi
  while IFS=$'\t' read -r number branch sha title; do
    publish_draft "$number" "$branch" "$sha" "$title" || failed=1
  done <<< "$drafts"
  return "$failed"
}

case "$mode" in
  check|run) check_login; scan_queue ;;
  install)
    [[ "$(uname -s)" == Darwin ]] || { echo 'Run this installer on the Mac with your GitHub CLI login.' >&2; exit 1; }
    check_login
    check_submission_access
    mkdir -p "$support" "$HOME/Library/LaunchAgents"
    dest="$support/left-to-solve.command"
    if [[ ! "$0" -ef "$dest" ]]; then /usr/bin/install -m 700 "$0" "$dest"; fi
    domain="gui/$(id -u)"
    # Build a complete replacement before touching the existing login item.
    tmp_dir=$(mktemp -d "$support/launchd.XXXXXXXX"); tmp="$tmp_dir/job.plist"
    trap 'rm -f "$tmp"; rmdir "$tmp_dir"' EXIT
    /usr/bin/plutil -create xml1 "$tmp"
    /usr/bin/plutil -insert Label -string "$label" "$tmp"
    /usr/bin/plutil -insert ProgramArguments -xml '<array/>' "$tmp"
    args=(/bin/bash "$dest" run "$gh_bin")
    for i in 0 1 2 3; do /usr/bin/plutil -insert "ProgramArguments.$i" -string "${args[$i]}" "$tmp"; done
    /usr/bin/plutil -insert RunAtLoad -bool YES "$tmp"
    /usr/bin/plutil -insert StartInterval -integer 600 "$tmp"
    /usr/bin/plutil -insert StandardErrorPath -string "$support/submit.log" "$tmp"
    /usr/bin/plutil -insert StandardOutPath -string "$support/submit.log" "$tmp"
    /usr/bin/plutil -lint "$tmp" >/dev/null
    /bin/launchctl bootout "$domain/$label" 2>/dev/null || true
    /usr/bin/install -m 600 "$tmp" "$plist"
    /bin/launchctl bootstrap "$domain" "$plist"
    /bin/launchctl print "$domain/$label" >/dev/null
    echo "Installed for $owner. Your Mac checks for verified Left to Solve drafts every 10 minutes while signed in."
    echo "Log: $support/submit.log"
    ;;
  uninstall)
    [[ "$(uname -s)" == Darwin ]] || exit 1
    /bin/launchctl bootout "gui/$(id -u)/$label" 2>/dev/null || true
    rm -f "$plist" "$support/left-to-solve.command"
    echo 'Removed the Left to Solve login item.'
    ;;
  *) echo 'Usage: left-to-solve.command [install|check|uninstall]' >&2; exit 2 ;;
esac
