import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype

/-!
# The factorial in the four-row Latin rectangle formula

Douglas S. Stones, MathOverflow 41345, https://mathoverflow.net/questions/41345 (CC BY-SA).
The displayed formula is attributed there to Athreya, Pranesachar and Singhi (1980)
and to Pranesachar (1981). We count labelled arrays, with distinct symbols in each
row and in each column. The case k=n is the ordinary four-row Latin rectangle.

For a fixed column-partition pattern, C is the number of nonsingleton blocks.
Only complementary pairs can share a symbol. Matching theta_i pairs of each
of the three complementary types leaves d=C−sum(theta) distinct symbols to
assign. The factor after absorbing the outer n! is the falling factorial
n(n−1)...(n−d+1). It is zero if d>n. For d≤n this places (n−d)! in the denominator.
-/

namespace OMA.S_mo_41345

open scoped BigOperators

/-- Distinct labels on each row and distinct labels in each column. -/
noncomputable def latinCount (k n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun a : Fin 4 → Fin k → Fin n =>
    (∀ i, Function.Injective (a i)) ∧ (∀ j, Function.Injective (fun i => a i j))).card

/-- The 15 partitions of four row positions. Pair indices are 12,13,14,23,24,34;
matching indices are 12|34, 13|24, 14|23; triple index i omits row i. -/
inductive Pattern where
  | discrete | pair (i : Fin 6) | matching (i : Fin 3) | triple (i : Fin 4) | all
  deriving DecidableEq, Fintype

abbrev Counts (k : ℕ) := Pattern → Fin (k+1)

def C {k : ℕ} (m : Counts k) : ℕ :=
  (∑ i : Fin 6, (m (.pair i)).val) + 2*(∑ i : Fin 3, (m (.matching i)).val) +
    (∑ i : Fin 4, (m (.triple i)).val) + (m .all).val

/-- The number of singleton positions in a specified row after fixing the nonsingletons. -/
def singles {k : ℕ} (m : Counts k) (r : Fin 4) : ℕ :=
  let b (i : Fin 6) := (m (.pair i)).val
  (m .discrete).val + (m (.triple r)).val +
    match r.val with
    | 0 => b 3+b 4+b 5
    | 1 => b 1+b 2+b 5
    | 2 => b 0+b 2+b 4
    | _ => b 0+b 1+b 3

def leftBlocks {k : ℕ} (m : Counts k) (i : Fin 3) : ℕ :=
  (m (.pair ⟨i.val, by omega⟩)).val + (m (.matching i)).val

def rightBlocks {k : ℕ} (m : Counts k) (i : Fin 3) : ℕ :=
  (m (.pair ⟨5-i.val, by omega⟩)).val + (m (.matching i)).val

/-- Choose the domain and image of a partial bijection of size h, and then the bijection. -/
def partialBijections (a b h : ℕ) : ℕ := a.choose h * b.choose h * h.factorial

def symbolAssignments (n d : ℕ) : ℕ := n.descFactorial d

def matchingSum {k : ℕ} (n : ℕ) (m : Counts k) : ℕ :=
  ∑ h : Fin 3 → Fin (k+1),
    (∏ i, partialBijections (leftBlocks m i) (rightBlocks m i) (h i).val) *
    symbolAssignments n (C m - ∑ i, (h i).val)

/-- Count the arrangements of columns with the given multiplicities. -/
def columnOrders {k : ℕ} (m : Counts k) : ℕ :=
  k.factorial / ∏ t : Pattern, (m t).val.factorial

/-- The four independent injections completing the rows. When k≤n their product
is exactly the source's S divided by ((n-k)!)^4. -/
def rowCompletions {k : ℕ} (n : ℕ) (m : Counts k) : ℕ :=
  ∏ r : Fin 4, (n-k+singles m r).descFactorial (singles m r)

def sieveWeight {k : ℕ} (m : Counts k) : ℤ :=
  (-1 : ℤ)^((∑ i : Fin 6, (m (.pair i)).val) + (m .all).val) *
    2^(∑ i : Fin 4, (m (.triple i)).val) * 6^(m .all).val

noncomputable def correctedFormula (k n : ℕ) : ℤ := by
  classical
  exact ∑ m : Counts k, if (∑ t : Pattern, (m t).val) = k then
    sieveWeight m * (columnOrders m : ℤ) * (matchingSum n m : ℤ) * (rowCompletions n m : ℤ)
    else 0

/-- The corrected finite formula and both branches of the factor in question. -/
theorem main :
    (∀ k n : ℕ, k ≤ n → (latinCount k n : ℤ) = correctedFormula k n) ∧
    (∀ n d : ℕ, d ≤ n → symbolAssignments n d * (n-d).factorial = n.factorial) ∧
    (∀ n d : ℕ, n < d → symbolAssignments n d = 0) := by
  sorry

end OMA.S_mo_41345
