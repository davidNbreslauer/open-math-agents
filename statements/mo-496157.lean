import Mathlib

/-!
# Integral equivalence of cyclic cubic norm forms

Source: https://mathoverflow.net/questions/496157
Credit: @davidNbreslauer

Stanley Yao Xiao asks whether the norm form in an integral basis starting
with 1 always belongs to the displayed family up to integral change of
variables. A cubic Galois extension is cyclic, since its Galois group has
prime order. An integer matrix with unit determinant gives precisely a
change of variables in GL₃(ℤ).
-/

namespace OMA.S_mo_496157

open scoped NumberField

def proposedForm (c₁ c₂ u s t : Int) : Int :=
  let c := c₁ ^ 2 - c₁ * c₂ + c₂ ^ 2
  (-(u ^ 3)) + 3 * c * (s ^ 2 - s * t + t ^ 2) * u +
    c * ((2 * c₁ - c₂) * s ^ 3 - 3 * (c₁ + c₂) * s ^ 2 * t +
      3 * (2 * c₂ - c₁) * s * t ^ 2 + (2 * c₁ - c₂) * t ^ 3)

theorem main :
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
      Module.finrank ℚ K = 3 →
      ∀ (b : Module.Basis (Fin 3) ℤ (𝓞 K)), b 0 = 1 →
      ∃ (c₁ c₂ : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ), IsUnit M.det ∧
        ∀ x : Fin 3 → ℤ,
          Algebra.norm ℚ ((b.equivFun.symm x : 𝓞 K) : K) =
            (proposedForm c₁ c₂ (M.mulVec x 0) (M.mulVec x 1) (M.mulVec x 2) : ℚ) := by
  sorry

end OMA.S_mo_496157
