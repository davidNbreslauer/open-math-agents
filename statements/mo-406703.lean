import Mathlib

/-!
# A nonlinear integral transform in Hilbert's fourth problem

Source: https://mathoverflow.net/questions/406703
Credit: @davidNbreslauer
-/

namespace OMA.S_mo_406703

/-- The nonlinear transform of a continuous function on the cylinder.
The second argument of the function is an angle modulo two pi. -/
noncomputable def transform (f : C(ℝ × Real.Angle, ℝ)) (x y : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..θ,
      Real.sin (θ - φ) *
        f (y * Real.cos φ - x * Real.sin φ, (φ : Real.Angle)) *
        f (y * Real.cos θ - x * Real.sin θ, (θ : Real.Angle))

/-- For a positive even function on the cylinder, is the transform constant
on the plane precisely when the function is independent of its real coordinate? -/
theorem main :
    ∀ f : C(ℝ × Real.Angle, ℝ),
      (∀ p θ, 0 < f (p, θ)) →
      (∀ p θ, f (-p, θ + (Real.pi : Real.Angle)) = f (p, θ)) →
      ((∃ c : ℝ, ∀ x y : ℝ, transform f x y = c) ↔
        ∀ (p q : ℝ) (θ : Real.Angle), f (p, θ) = f (q, θ)) := by
  sorry

end OMA.S_mo_406703
