import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Exponential contraction for the projection on horospheres

Source: https://mathoverflow.net/questions/273746
Credit: M. Dus (original problem), @davidNbreslauer (formalization).

A Busemann function determines the horosphere at level h and the closed horoball
below that level. The four-point condition specifies Gromov hyperbolicity.
Length is the extended total variation of a path on the closed unit interval.
The edited endpoint question allows an additive nearest-point error C. Its
last variant asks for the estimate only beyond a uniform separation threshold.
-/

namespace OMA.S_mo_273746
open Filter Set
noncomputable section

/-- The Gromov four-point convention for delta-hyperbolicity. -/
def FourPoint {X : Type*} [MetricSpace X] (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ a b c d : X, dist a c + dist b d ≤
    max (dist a b + dist c d) (dist a d + dist b c) + 2*δ

/-- The parameter starts at zero. The level can be shifted separately. -/
def IsBusemann {X : Type*} [MetricSpace X] (b : X → ℝ) : Prop :=
  ∃ ray : ℝ → X, (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (ray s) (ray t) = |s-t|) ∧
    ∀ x, Tendsto (fun t => dist x (ray t) - t) atTop (nhds (b x))

def Nearby {X : Type*} [MetricSpace X] (b : X → ℝ) (h C : ℝ) (x p : X) : Prop :=
  b p = h ∧ ∀ z, b z = h → dist x p ≤ dist x z + C

def Projection {X : Type*} [MetricSpace X] (b : X → ℝ) (h : ℝ) (π : X → X) : Prop :=
  ∀ x, Nearby b h 0 x (π x) ∧ ∀ p, Nearby b h 0 x p → p = π x

def Outside {X : Type*} [MetricSpace X] (b : X → ℝ) (h k : ℝ) (γ : ℝ → X) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, h < b (γ t) ∧ ∀ z, b z = h → k ≤ dist (γ t) z

def LengthClaim : Prop :=
  ∀ (X : Type) [MetricSpace X] (δ : ℝ), FourPoint (X := X) δ →
  ∀ (b : X → ℝ), IsBusemann b → ∀ (h : ℝ) (π : X → X), Projection b h π →
  ∃ α : ℝ, 0 < α ∧ ∀ (k : ℝ), 0 < k → ∀ γ : ℝ → X,
    ContinuousOn γ (Icc 0 1) → eVariationOn γ (Icc 0 1) ≠ ⊤ → Outside b h k γ →
    eVariationOn (π ∘ γ) (Icc 0 1) ≤ ENNReal.ofReal (Real.exp (-α*k)) * eVariationOn γ (Icc 0 1)

/-- With zero error these are nearest points. A nonnegative error C permits coarse projections. -/
def EndpointAt {X : Type*} [MetricSpace X] (b : X → ℝ) (h C α A : ℝ) : Prop :=
  ∀ (k : ℝ), 0 < k → ∀ (γ : ℝ → X), ContinuousOn γ (Icc 0 1) → Outside b h k γ →
    ∀ p q : X, Nearby b h C (γ 0) p → Nearby b h C (γ 1) q → A ≤ dist p q →
      Real.exp (α*k) * dist p q ≤ dist (γ 0) (γ 1)

def EndpointClaim : Prop :=
  ∀ (X : Type) [MetricSpace X] (δ : ℝ), FourPoint (X := X) δ →
  ∀ (b : X → ℝ), IsBusemann b → ∀ h C : ℝ, 0 ≤ C →
    ∃ α : ℝ, 0 < α ∧ EndpointAt b h C α 0

/-- The optional separation threshold may depend on the hyperbolicity and projection-error parameters. -/
def ThresholdClaim : Prop :=
  ∀ δ C : ℝ, 0 ≤ δ → 0 ≤ C → ∃ A : ℝ, 0 ≤ A ∧
    ∀ (X : Type) [MetricSpace X], FourPoint (X := X) δ →
      ∀ (b : X → ℝ), IsBusemann b → ∀ h : ℝ, ∃ α : ℝ, 0 < α ∧ EndpointAt b h C α A

/-- The length assertion and the two endpoint assertions in the question. -/
theorem main : LengthClaim ∧ EndpointClaim ∧ ThresholdClaim := by
  sorry

end
end OMA.S_mo_273746
