import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Probability.BrownianMotion.Basic

/-!
# Finite-time total loss under logarithmic survival feedback
Original question by user128095, https://mathoverflow.net/questions/373917.
The cutoff model is Definition 2.1 of Nadtochiy and Shkolnikov,
doi:10.1214/18-AAP1403. Formalization by @davidNbreslauer with Codex.

At y=1/10000 and C=1/2, the total-loss time, defined via the running
infimum, is at most 1/10000. The Brownian driver has genuine independent
Gaussian increments and almost surely continuous paths. The equation holds
at times strictly before total loss, and its logarithm is taken at the
survival probability of the first time the path reaches a nonpositive value.

An eternally surviving positive path whose minimum is attained on each
finite interval has zero probability. Lower semicontinuity is sufficient,
including continuous paths and càdlàg paths with only downward jumps.
The result addresses any process satisfying the given model; existence of a
solution for deterministic initial data is a distinct question.
-/

open ProbabilityTheory MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology
namespace OMA.S_mo_373917
noncomputable section

/-- Staying a positive distance above zero is the complement of the event
that the running infimum is nonpositive. -/
def safePath {Ω : Type*} (Y : ℝ → Ω → ℝ) (t : ℝ) : Set Ω :=
  {ω | ∃ d : ℝ, 0<d ∧ ∀ r ∈ Icc 0 t, d ≤ Y r ω}

def lossTime {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℝ → Ω → ℝ) : ℝ≥0∞ :=
  sInf {u | ∃ t : ℝ, 0≤t ∧ u = ENNReal.ofReal t ∧ P.real (safePath Y t) = 0}


def hitTime {Ω : Type*} (Y : ℝ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  sInf {u | ∃ r : ℝ, 0≤r ∧ u=ENNReal.ofReal r ∧ Y r ω ≤ 0}


theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal W P)
    (hRec : ∀ t : ℝ≥0, (t:ℝ≥0∞) < lossTime P Y → ∀ᵐ ω ∂P,
      Y t ω = 1/10000+(t:ℝ)+W t ω+
        (1/2)*min 1 (max (Y t ω+1) 0)*log (P.real {v | (t:ℝ≥0∞) < hitTime Y v})),
    lossTime P Y ≤ ENNReal.ofReal (1/10000) ∧
    P.real {ω | ∀ t : ℝ, 0≤t → ω ∈ safePath Y t} = 0 ∧
    ((∀ᵐ ω ∂P, hitTime Y ω = ⊤ → ∀ t : ℝ, 0≤t →
      LowerSemicontinuousOn (fun r => Y r ω) (Icc 0 t)) →
      P.real {ω | hitTime Y ω = ⊤} = 0) := by
  sorry

end
end OMA.S_mo_373917
