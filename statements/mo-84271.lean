import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# A fluctuation limit for the sizes of conjugacy classes of the symmetric group

Source: https://mathoverflow.net/questions/84271
Credit: Igor Rivin (original question), @davidNbreslauer (formalization).

A class of S_n is chosen uniformly among all conjugacy classes, so the empirical
CDF counts classes rather than weighting them by the number of permutations
they contain. This is the unweighted interpretation clarified in the discussion
on the question. The statistic is written as log(n! / classSize), an explicit
affine transformation of minus the log of the class size at fixed n. Centering
at T (log T)^2 and scaling by T log T gives the standard Gumbel law translated
by minus Euler's constant, where T = sqrt(6n)/pi.
-/

namespace OMA.S_mo_84271
open Finset Filter
open scoped Topology
noncomputable section

abbrev Classes (n : ℕ) := ConjClasses (Equiv.Perm (Fin n))

/-- Number of permutations in a conjugacy class. -/
def classSize {n : ℕ} (c : Classes n) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin n) // ConjClasses.mk σ = c}

def scale (n : ℕ) : ℝ := Real.sqrt (6*(n:ℝ)) / Real.pi

def statistic {n : ℕ} (c : Classes n) : ℝ :=
  (Real.log ((n.factorial : ℝ) / (classSize c : ℝ)) -
    scale n * (Real.log (scale n))^2) / (scale n * Real.log (scale n))

/-- Each conjugacy class has equal mass. -/
def cdf (n : ℕ) (x : ℝ) : ℝ :=
  (Nat.card {c : Classes n // statistic c ≤ x} : ℝ) / (Nat.card (Classes n) : ℝ)


theorem main : ∀ x : ℝ, Filter.Tendsto (fun n : ℕ => cdf n x) Filter.atTop
    (𝓝 (Real.exp (-Real.exp (-(x + Real.eulerMascheroniConstant))))) := by
  sorry

end
end OMA.S_mo_84271
