import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# A toroidal version of Rubik's cube: how many shuffles?

Source: https://mathoverflow.net/questions/271115 (Marcel van de Vel)
Credit: @davidNbreslauer

Each horizontal layer independently rotates every row by a chosen offset; a vertical layer
does the same to columns. An HV shuffle is one horizontal layer followed by one vertical
layer. This differs from counting rotations of individual rows or columns separately.
Question 1 asks whether the one-VH transversal property and the quoted diameter bound
extend to all side lengths. Question 2 asks how close the diameter can be to the known
linear counting lower bound. We use equality of growth order for the latter, because the
source gives no conjectured exact constant. Both questions are retained below.
-/

namespace OMA.S_mo_271115

open scoped Classical

abbrev Cell (n : ℕ) := ZMod n × ZMod n
abbrev Layer (n : ℕ) := ZMod n → ZMod n
abbrev Shuffle (n : ℕ) := Layer n × Layer n
abbrev State (n : ℕ) := Cell n → ZMod n

def horizontal {n : ℕ} (h : Layer n) (x : Cell n) : Cell n := (x.1, x.2 + h x.1)
def vertical {n : ℕ} (v : Layer n) (x : Cell n) : Cell n := (x.1 + v x.2, x.2)

def applyHV {n : ℕ} (q : Shuffle n) (x : Cell n) : Cell n := vertical q.2 (horizontal q.1 x)

def run {n : ℕ} (w : List (Shuffle n)) (x : Cell n) : Cell n := w.foldl (fun z q => applyHV q z) x

def balanced {n : ℕ} [NeZero n] (s : State n) : Prop :=
  ∀ a, (Finset.univ.filter (fun x => s x = a)).card = n

def realizes {n : ℕ} (s t : State n) (w : List (Shuffle n)) : Prop := ∀ x, t (run w x) = s x

def within (n B : ℕ) [NeZero n] : Prop :=
  ∀ s t : State n, balanced s → balanced t →
    ∃ w : List (Shuffle n), w.length ≤ B ∧ realizes s t w

def oneVH (n : ℕ) [NeZero n] : Prop :=
  ∀ S : Finset (Cell n), S.card = n → ∃ v h : Layer n,
    (S.image (fun x => (horizontal h (vertical v x)).2)).card = n

/-- The base parameter indexes the actual side length n = m + 2. The sharp extension
and the linear diameter question use precisely the same coloring and shuffle model. -/
theorem main :
    (∀ m : ℕ, oneVH (m+2) ∧
      within (m+2) (if Even (m+2) then 6*(m+2)-3 else 6*(m+2)+3)) ∧
    ((∃ C : ℕ, ∀ m : ℕ, within (m+2) (C*(m+2))) ∧
     ∃ q : ℕ, 0 < q ∧ ∀ m B : ℕ, within (m+2) B → m+2 ≤ q*(B+1)) := by
  sorry

end OMA.S_mo_271115
