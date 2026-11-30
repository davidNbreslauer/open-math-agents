import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.BigOperators

/-!
# Exact counting of labeled proper 3-colorings by small independent sets

Source: https://mathoverflow.net/questions/347610 (MathOverflow, CC BY-SA).
Credit: @davidNbreslauer.

The question asks for the complexity of scanning independent sets of at most n/3
vertices and the author asks how to correct duplicate counting. A proper coloring
uses three named colors, any of which can be absent. Assign it to the first color
in label order whose class has size at most floor(n/3). For each candidate anchor,
two-color the remaining induced graph, form its list of bipartition side sizes,
and use the table below to count the two-colorings at each first-side size.
The decision test is exact and the corrected scan returns the labeled count.

The number of candidate subsets is bounded by T(n) = sum_{k≤n/3} choose(n,k),
with equality on the edgeless graph. A four-clique with n isolated vertices is a
negative decision input with at least T(n) independent candidates. The final
integer bounds give the common exponential base 3/2^(2/3), about 1.88988, up
to polynomial factors. The scan and each per-candidate table use polynomial
space. For the source's separate literature question, Zhu, Wu and Shao obtained
O(1.588^n) exact counting by a different algorithm (Discrete Applied Mathematics
322 (2022), 74–93, https://doi.org/10.1016/j.dam.2022.08.002).
-/

namespace OMA.S_mo_347610

open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def Independent (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y

abbrev Proper (G : SimpleGraph V) :=
  {f : V → Fin 3 // ∀ x y, G.Adj x y → f x ≠ f y}

noncomputable def smallSets (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact univ.filter fun A => A.card ≤ Fintype.card V / 3 ∧ Independent G A

/-- The two remaining colors are ordered by their original labels. -/
def firstOK (q : ℕ) (a : Fin 3) (u v : ℕ) : Prop :=
  (a = 0 ∨ q < u) ∧ (a ≠ 2 ∨ q < v)

noncomputable def allowed (q u v : ℕ) : Finset (Fin 3) := by
  classical exact univ.filter fun a => firstOK q a u v

end OMA.S_mo_347610

namespace OMA.S_mo_347610.Residual

open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev BiColor (G : SimpleGraph V) := {f : V → Bool // ∀ x y, G.Adj x y → f x ≠ f y}

noncomputable def partSize {G : SimpleGraph V} (f : BiColor G) (c : G.ConnectedComponent) (b : Bool) : ℕ := by
  classical exact (univ.filter fun x => G.connectedComponentMk x = c ∧ f.val x = b).card

/-- One bounded coefficient row. Subtraction is used only for nonnegative source indices. -/
def table (W : ℕ) : List (ℕ × ℕ) → Vector ℕ (W+1)
  | [] => Vector.ofFn fun j => if j.val = 0 then 1 else 0
  | (p,q)::xs =>
    let old := table W xs
    Vector.ofFn fun j =>
      (if p ≤ j.val then old.get ⟨j.val - p, Nat.lt_of_le_of_lt (Nat.sub_le ..) j.isLt⟩ else 0) +
      (if q ≤ j.val then old.get ⟨j.val - q, Nat.lt_of_le_of_lt (Nat.sub_le ..) j.isLt⟩ else 0)

noncomputable def sizes {G : SimpleGraph V} (f : BiColor G) : List (ℕ × ℕ) := by
  classical
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  exact (univ : Finset G.ConnectedComponent).toList.map fun c => (partSize f c false, partSize f c true)

end OMA.S_mo_347610.Residual

namespace OMA.S_mo_347610

open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The reference bipartition may be any one obtained by a graph traversal. -/
noncomputable def anchorCount (G : SimpleGraph V) (A : Finset V) : ℕ := by
  classical
  let m := (Aᶜ : Finset V).card
  exact if h : Nonempty (Residual.BiColor (G.induce (↑Aᶜ : Set V))) then
    let row := Residual.table m (Residual.sizes (Classical.choice h))
    ∑ i : Fin (m+1), row.get i * (allowed (Fintype.card V / 3) i.val (m-i.val)).card
  else 0

noncomputable def scanCount (G : SimpleGraph V) : ℕ := ∑ A ∈ smallSets G, anchorCount G A

def scanSize (n : ℕ) : ℕ := ∑ k ∈ range (n/3+1), n.choose k

/-- A four-clique disjoint from n isolated vertices. -/
def hardDecision (n : ℕ) : SimpleGraph (Fin 4 ⊕ Fin n) where
  Adj x y := x ≠ y ∧ x.isLeft ∧ y.isLeft
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end OMA.S_mo_347610

namespace OMA.S_mo_347610

theorem main :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (Nonempty (Proper G) ↔ ∃ A ∈ smallSets G,
        Nonempty (Residual.BiColor (G.induce (↑Aᶜ : Set (Fin n)))) ) ∧
      Nat.card (Proper G) = scanCount G ∧ (smallSets G).card ≤ scanSize n) ∧
    (∀ n : ℕ, (smallSets (⊥ : SimpleGraph (Fin n))).card = scanSize n ∧
      ¬ Nonempty (Proper (hardDecision n)) ∧ scanSize n ≤ (smallSets (hardDecision n)).card) ∧
    (∀ n : ℕ, scanSize n * 2^(n-n/3) ≤ 3^n ∧
      3^n ≤ (n+1) * (scanSize n * 2^(n-n/3))) := by
  sorry

end OMA.S_mo_347610
