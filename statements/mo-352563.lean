import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Two congruent convex pieces of greatest area in a triangle

The first question asks for an optimal cut of each nondegenerate triangle. A cut
is specified by a rigid motion (reflections allowed) and a separating line.
Intersect one side of the triangle with the inverse image of the other side.
The two interiors must be disjoint and the boundaries may touch.

The second question asks for a triangle whose best cut wastes the greatest
fraction. The witness is a triple of vertices. Euclidean similarities preserve
the fraction, so no uniqueness of a positioned triangle is presumed.
This is the two-piece area problem posed by R. Nandakumar. The post also suggests
generalizations to other containers, more pieces, and perimeter.
Source: https://mathoverflow.net/questions/352563
-/
namespace OMA.S_mo_352563
open Set MeasureTheory
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Motion := Plane ≃ᵃⁱ[ℝ] Plane

def triangle (v : Fin 3 → Plane) : Set Plane := convexHull ℝ (range v)

def fits (T K : Set Plane) (g : Motion) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
    K ⊆ T ∧ g '' K ⊆ T ∧ Disjoint (interior K) (interior (g '' K))

def cut (T : Set Plane) (g : Motion) (f : StrongDual ℝ Plane) (u : ℝ) : Set Plane :=
  (T ∩ g ⁻¹' T) ∩ ((f ⁻¹' Iic u) ∩ g ⁻¹' (f ⁻¹' Ici u))

def best (T K : Set Plane) (g : Motion) : Prop :=
  fits T K g ∧ ∀ (L : Set Plane) (h : Motion), fits T L h → volume L ≤ volume K

/-- Twice the area of one piece divided by the area of the triangle. -/
def fraction (T K : Set Plane) : ℝ := 2 * (volume K).toReal / (volume T).toReal

theorem main :
    (∀ v : Fin 3 → Plane, (interior (triangle v)).Nonempty →
      ∃ (g : Motion) (f : StrongDual ℝ Plane) (u : ℝ),
        f ≠ 0 ∧ best (triangle v) (cut (triangle v) g f u) g) ∧
    (∃ (v : Fin 3 → Plane) (K : Set Plane) (g : Motion),
      (interior (triangle v)).Nonempty ∧ best (triangle v) K g ∧
      ∀ (w : Fin 3 → Plane), (interior (triangle w)).Nonempty →
        ∃ (L : Set Plane) (h : Motion),
          fits (triangle w) L h ∧ fraction (triangle v) K ≤ fraction (triangle w) L) := by
  sorry

end
end OMA.S_mo_352563
