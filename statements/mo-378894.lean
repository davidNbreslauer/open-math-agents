import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The smallest identity norm over orthogonal completions

Iosif Pinelis, MathOverflow 378894, CC BY-SA 4.0.
https://mathoverflow.net/questions/378894

The prescribed vectors are precisely the first two columns. The first two rows define the
source norm. The resulting optimum is attained and is the limit of the reciprocals of
explicit finite maxima. The last equivalence also tests any proposed positive bound using
only the input columns, finite digit matrices and the breakpoints of two piecewise affine
functions. The indexing convention allows every dimension at least two.
-/

namespace OMA.S_mo_378894
open Finset Matrix Topology

abbrev Frame (n : ℕ) := Fin n → ℝ
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def Completion {m : ℕ} (c d : Frame (m+2)) (Q : Square (m+2)) : Prop :=
  Q.transpose * Q = 1 ∧ (∀ i, Q i 0 = c i) ∧ ∀ i, Q i 1 = d i

def planeSum {n : ℕ} (a b : Frame n) (x y : ℝ) : ℝ :=
  ∑ i, |a i*x+b i*y|

def normAtMost {n : ℕ} (a b : Frame n) (t : ℝ) : Prop :=
  ∀ x y : ℝ, |x|+|y| ≤ t * planeSum a b x y

noncomputable def breaks {n : ℕ} (v w : Frame n) : Finset ℝ := by
  classical
  exact insert 0 (insert 1 ((Finset.univ.image (fun i => -w i/v i)).filter (fun t => 0≤t ∧ t≤1)))

def strip {n : ℕ} (v w : Frame n) (t : ℝ) : ℝ :=
  ∑ i, |v i*t+w i|

/-- Prescribed rows and columns match in their four common entries. -/
def rowBlock {m : ℕ} (c d a b : Frame (m+2)) : Prop :=
  a 0=c 0 ∧ a 1=d 0 ∧ b 0=c 1 ∧ b 1=d 1

def orthoPair {n : ℕ} (a b : Frame n) : Prop :=
  dotProduct a a=1 ∧ dotProduct b b=1 ∧ dotProduct a b=0

def finiteFloor {n : ℕ} (a b : Frame n) (c : ℝ) : Prop :=
  ∀ s ∈ ({(-1:ℝ),1} : Finset ℝ),
    ∀ z ∈ breaks (fun i => a i-s*b i) (fun i => s*b i),
      c ≤ strip (fun i => a i-s*b i) (fun i => s*b i) z

/-- A division-free feasibility description, with only polynomial expressions and absolute
values of polynomials. A row of simultaneous zeros imposes the harmless test 0 ≤ 0. -/
def polynomialFloor {n} (a b : Frame n) (v : ℝ) : Prop :=
  v ≤ planeSum a b 1 0 ∧ v ≤ planeSum a b 0 1 ∧
  ∀ j, v*(|b j|+|a j|) ≤ planeSum a b (b j) (-a j)

abbrev Digit (k : ℕ) := Fin (2*(k+1)+1)

noncomputable def eps (k : ℕ) : ℝ := 1/((k:ℝ)+1)

noncomputable def entry (k : ℕ) (u : Digit k) : ℝ := (u.val:ℝ)/((k:ℝ)+1)-1

noncomputable def decode {m : ℕ} (k : ℕ) (z : Fin (m+2) → Fin (m+2) → Digit k) : Square (m+2) :=
  fun i j => entry k (z i j)

def gram {n : ℕ} (Q : Square n) (i j : Fin n) := ∑ l, Q l i * Q l j

/-- A finite feasibility test. All matrix entries are chosen on an explicit equally spaced
grid. The tolerances allow rounding a true orthogonal completion in any dimension. -/
def passes {m : ℕ} (c d : Frame (m+2)) (v : ℝ) (k : ℕ) : Prop :=
  ∃ z : Fin (m+2) → Fin (m+2) → Digit k,
    let Q := decode k z
    (∀ i j, |gram Q i j - (if i=j then 1 else 0)| ≤ 2*(m+2:ℕ)*eps k) ∧
    (∀ i, |Q i 0-c i| ≤ eps k ∧ |Q i 1-d i| ≤ eps k) ∧
    finiteFloor (Q 0) (Q 1) (v-(m+2:ℕ)*eps k)

noncomputable def trials {m} (c d : Frame (m+2)) (k : ℕ) : Finset ℕ := by
  classical
  exact insert 0 ((range ((k+1)*(m+2)+1)).filter (fun j => ∀ l≤k, passes c d ((j:ℝ)/((k:ℝ)+1)) l))

noncomputable def estimate {m} (c d : Frame (m+2)) (k : ℕ) : ℝ :=
  ((trials c d k).max' (by exact ⟨0,by simp [trials]⟩):ℝ)/((k:ℝ)+1)

theorem main :
    ∀ {m : ℕ} (c d : Frame (m+2)), orthoPair c d →
(∀ a b : Frame (m+2), (∃ Q, Completion c d Q ∧ Q 0=a ∧ Q 1=b) ↔
      orthoPair a b ∧ rowBlock c d a b) ∧
    (∀ t : ℝ, 0<t → ((∃ Q, Completion c d Q ∧ normAtMost (Q 0) (Q 1) t) ↔
      ∃ a b, orthoPair a b ∧ rowBlock c d a b ∧ polynomialFloor a b t⁻¹)) ∧
    ∃ v : ℝ, 0<v ∧ Filter.Tendsto (fun k => (estimate c d k)⁻¹) Filter.atTop (𝓝 v) ∧
      (∃ Q, Completion c d Q ∧ normAtMost (Q 0) (Q 1) v) ∧
      (∀ t : ℝ, (∃ Q, Completion c d Q ∧ normAtMost (Q 0) (Q 1) t) ↔ v≤t) ∧
      (∀ t : ℝ, 0<t → ((∃ Q, Completion c d Q ∧ normAtMost (Q 0) (Q 1) t) ↔
        ∀ k : ℕ, passes c d t⁻¹ k)) := by
  sorry

end OMA.S_mo_378894
