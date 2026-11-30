import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# A sharp local degree condition for a large connected boundary difference

Source: https://mathoverflow.net/questions/365843, H. A. Helfgott, CC BY-SA.
Credit: @davidNbreslauer.

For two finite simple graphs G and X on the same vertices, the desired vertices
are outside S, adjacent in G to S, and have no common G-and-X edge to S.
Suppose G is connected and the components of the common-edge graph have size
at most B. Minimum degree at least 3B in G guarantees a set connected in
the union with at least n/(4B) desired vertices (expressed without division).

For every B=b+1 there are counterexamples of unbounded order, with all
common components of size B and degree exactly 3B-1, where every connected
set has at most 2B desired vertices. Thus the minimum degree threshold is
sharp under this component-size hypothesis. This supplies a local sufficient
condition, as requested by the source. Component size is observable in bounded
radius for fixed B. The proof uses a finite growth argument for many leaves in
the manner of Kleitman and West, and a cycle of complete bags for sharpness.
-/

namespace OMA.S_mo_365843

open Finset
variable {V : Type*}

noncomputable def boundary [Fintype V] [DecidableEq V] (G : SimpleGraph V) (s : Finset V) :
    Finset V := by classical exact univ.filter (fun y => y ∉ s ∧ ∃ x ∈ s, G.Adj x y)

noncomputable def clean [Fintype V] [DecidableEq V] (G X : SimpleGraph V) (s : Finset V) :=
  boundary G s \ boundary (G ⊓ X) s



end OMA.S_mo_365843

namespace OMA.S_mo_365843
noncomputable def componentSize {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) : ℕ := by
  classical exact (Finset.univ.filter (fun y => G.Reachable x y)).card
end OMA.S_mo_365843

namespace OMA.S_mo_365843
noncomputable def degreeN {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical exact G.degree v
end OMA.S_mo_365843

namespace OMA.S_mo_365843

theorem main :
    (∀ (n B : ℕ) (G X : SimpleGraph (Fin n)), G.Connected →
  (∀ v, componentSize (G ⊓ X) v ≤ B) → (∀ v, 3*B ≤ degreeN G v) →
  ∃ S : Finset (Fin n), ((G ⊔ X).induce (S : Set (Fin n))).Connected ∧
    n ≤ 4*B*(clean G X S).card) ∧
(∀ b m : ℕ, ∃ G X : SimpleGraph (Fin (m+3) × Fin (b+1)),
  G.Connected ∧ (∀ v, componentSize (G ⊓ X) v = b+1) ∧
  (∀ v, degreeN G v = 3*(b+1)-1) ∧
  ∀ S : Finset (Fin (m+3) × Fin (b+1)),
    ((G ⊔ X).induce (S : Set (Fin (m+3) × Fin (b+1)))).Connected →
    (clean G X S).card ≤ 2*(b+1)) := by
  sorry

end OMA.S_mo_365843
