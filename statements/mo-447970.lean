import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Unit-area rectangles packed into a semicircle of area n

MathOverflow 447970, posed by Dan.
https://mathoverflow.net/questions/447970

The proposed unrestricted optimality of the greedy stack and the asymptotic
for the explicitly specified stack count are represented separately.
-/

namespace OMA.S_mo_447970
open Real Filter Set
noncomputable section

def radius (n : ℕ) : ℝ := Real.sqrt (2*n/Real.pi)
def width (n : ℕ) (y : ℝ) : ℝ := 2 * Real.sqrt ((radius n)^2-y^2)
def inSemidisk (n : ℕ) (X : ℝ × ℝ) : Prop := 0 ≤ X.2 ∧ X.1^2 + X.2^2 ≤ (radius n)^2

structure Rectangle where
  x : ℝ
  y : ℝ
  a : ℝ
  b : ℝ
  angle : ℝ

def image (R : Rectangle) (s t : ℝ) : ℝ × ℝ :=
  (R.x + s*R.a*cos R.angle - t*R.b*sin R.angle,
   R.y + s*R.a*sin R.angle + t*R.b*cos R.angle)

def interiorPoints (R : Rectangle) : Set (ℝ × ℝ) :=
  {p | ∃ s t : ℝ, |s| < 1 ∧ |t| < 1 ∧ image R s t = p}

def admissible (n : ℕ) (R : Rectangle) : Prop :=
  0 < R.a ∧ 0 < R.b ∧ 4*R.a*R.b = 1 ∧
  ∀ s t : ℝ, |s| ≤ 1 → |t| ≤ 1 → inSemidisk n (image R s t)

def packing (n k : ℕ) : Prop :=
  ∃ P : Fin k → Rectangle, (∀ i, admissible n (P i)) ∧
    ∀ i j, i ≠ j → Disjoint (interiorPoints (P i)) (interiorPoints (P j))

def stack (n k : ℕ) : Prop :=
  ∃ levels : ℕ → ℝ, levels 0 = 0 ∧ ∀ i < k, IsLeast
    {z : ℝ | levels i < z ∧ z ≤ radius n ∧ (z-levels i)*width n z = 1}
    (levels (i+1))

def largest (n : ℕ) (P : ℕ → Prop) : ℕ := by
  classical
  exact ((Finset.range (n+1)).filter P).sup id

def packedCount (n : ℕ) : ℕ := largest n (packing n)
def stackCount (n : ℕ) : ℕ := largest n (stack n)
def leftovers (n : ℕ) : ℕ := n - stackCount n

def optimality : Prop := ∀ n : ℕ, 0 < n → packedCount n = stackCount n
def stackAsymptotic : Prop := ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
  |(leftovers n : ℝ) - Real.log n / 6| ≤ C

theorem main : optimality ∧ stackAsymptotic := by
  sorry

end
end OMA.S_mo_447970
