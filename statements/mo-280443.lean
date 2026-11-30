import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Edge-disjoint labelled trees and forests

Gil Kalai, MathOverflow 280443 (https://mathoverflow.net/questions/280443, CC BY-SA).
The six counts are ordered tuples or distinct labelled union graphs, as requested.
Trees in the first two counts span the common vertex set. In the next two counts a
tree on one vertex retains its vertex label even though its edge set is empty.
A rooted spanning forest has one distinguished vertex in each component. This ordinary
convention gives an extra factor n at k = 1 compared with the source's Cayley
normalization. Fixing the first tree's root at label zero gives its stated normalization.

The formula uses Kirchhoff cofactors on individual vertex blocks and
inclusion–exclusion on the set of edges of each proposed union.
-/

namespace OMA.S_mo_280443

open scoped BigOperators

abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Edges (n : ℕ) := Finset (Edge n)
abbrev Vertices (n : ℕ) := Finset (Fin n)

/-- The three fields are the vertex support, edge set, and set of distinguished roots. -/
abbrev Object (n : ℕ) := Vertices n × Edges n × Vertices n

inductive Kind where
  | spanningTree | smallerTree | forest | rootedForest | fixedFirstRoot
  deriving DecidableEq

def adj {n : ℕ} (Y : Edges n) (u v : Fin n) : Prop :=
  ∃ e ∈ Y, (e.val.1 = u ∧ e.val.2 = v) ∨ (e.val.1 = v ∧ e.val.2 = u)

def graph {n : ℕ} (Y : Edges n) : SimpleGraph (Fin n) where
  Adj := adj Y
  symm := by
    constructor
    rintro _ _ ⟨e, he, h|h⟩
    · exact ⟨e, he, Or.inr h⟩
    · exact ⟨e, he, Or.inl h⟩
  loopless := by
    constructor
    intro v
    rintro ⟨e, _, h|h⟩ <;> exact (ne_of_lt e.property) (h.1.trans h.2.symm)

/-- Index j is zero-based, so the jth forest in Lean has j+1 components. -/
def edgeNumber (t : Kind) (n j : ℕ) : ℕ :=
  if t = .spanningTree then n-1 else n-(j+1)

def admissible {n : ℕ} (t : Kind) (j : ℕ) (o : Object n) : Prop :=
  let W := o.1
  let Y := o.2.1
  let R := o.2.2
  (∀ e ∈ Y, e.val.1 ∈ W ∧ e.val.2 ∈ W) ∧ Y.card = edgeNumber t n j ∧
  match t with
  | .spanningTree => W = Finset.univ ∧ R = ∅ ∧ (graph Y).IsTree
  | .smallerTree => W.card = n-j ∧ R = ∅ ∧ ((graph Y).induce (↑W : Set (Fin n))).IsTree
  | .forest => W = Finset.univ ∧ R = ∅ ∧ (graph Y).IsAcyclic
  | .rootedForest | .fixedFirstRoot =>
    W = Finset.univ ∧ (graph Y).IsAcyclic ∧
    (∀ v : Fin n, ∃! r : Fin n, r ∈ R ∧ (graph Y).Reachable v r) ∧
    (t = .fixedFirstRoot → j = 0 → ∀ r ∈ R, r.val = 0)

noncomputable def tuples (t : Kind) (n k : ℕ) : Finset (Fin k → Object n) := by
  classical
  exact Finset.univ.filter fun a =>
    (∀ j, admissible t j.val (a j)) ∧
    ∀ i j, i ≠ j → Disjoint (a i).2.1 (a j).2.1

noncomputable def unions (t : Kind) (n k : ℕ) : Finset (Edges n) := by
  classical
  exact (tuples t n k).image fun a => Finset.univ.biUnion fun i => (a i).2.1

/-- Principal Laplacian minor of the subgraph on W, removing its least vertex. -/
noncomputable def treeMinor {n : ℕ} (Y : Edges n) (W : Vertices n) : ℤ := by
  classical
  by_cases h : W.Nonempty
  · let I := {i : Fin n // i ∈ W ∧ i ≠ W.min' h}
    let L : Matrix I I ℤ := fun i j =>
      if i = j then ((W.filter (adj Y i.val)).card : ℤ)
      else if adj Y i.val j.val then -1 else 0
    exact L.det
  · exact 0

def partition {n : ℕ} (P : Finset (Vertices n)) (i : ℕ) : Prop :=
  P.card = i ∧ (∀ B ∈ P, B.Nonempty) ∧
    ∀ v : Fin n, ∃! B : Vertices n, B ∈ P ∧ v ∈ B

/-- Counts one object allowed to use edges of Y without enumerating any tuples. -/
noncomputable def blockCount {n : ℕ} (t : Kind) (j : ℕ) (Y : Edges n) : ℤ := by
  classical
  exact match t with
  | .spanningTree => treeMinor Y Finset.univ
  | .smallerTree =>
    ∑ W : Vertices n, if W.card = n-j then treeMinor Y W else 0
  | .forest | .rootedForest | .fixedFirstRoot =>
    ∑ P : Finset (Vertices n), if partition P (j+1) then
      ∏ B ∈ P, treeMinor Y B *
        (if t = .forest ∨ (t = .fixedFirstRoot ∧ j = 0) then 1 else (B.card : ℤ))
    else 0

/-- Coefficient for the exact union X. At the prescribed total cardinality,
covering all edges forces the factors to be pairwise edge-disjoint. -/
noncomputable def coefficient {n : ℕ} (t : Kind) (k : ℕ) (X : Edges n) : ℤ := by
  classical
  exact if X.card = ∑ j : Fin k, edgeNumber t n j.val then
    ∑ Y ∈ X.powerset, (-1 : ℤ)^(X.card-Y.card) * ∏ j : Fin k, blockCount t j.val Y
  else 0

noncomputable def tupleFormula (t : Kind) (n k : ℕ) : ℤ :=
  ∑ X : Edges n, coefficient t k X

noncomputable def unionFormula (t : Kind) (n k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun X : Edges n => 0 < coefficient t k X).card

/-- The six requested labelled enumeration formulas and the first-root normalization. -/
theorem main : ∀ n k : ℕ, 0 < n → 0 < k →
    ((tuples .spanningTree n k).card : ℤ) = tupleFormula .spanningTree n k ∧
    (unions .spanningTree n k).card = unionFormula .spanningTree n k ∧
    (k ≤ n →
      ((tuples .smallerTree n k).card : ℤ) = tupleFormula .smallerTree n k ∧
      (unions .smallerTree n k).card = unionFormula .smallerTree n k ∧
      ((tuples .forest n k).card : ℤ) = tupleFormula .forest n k ∧
      ((tuples .rootedForest n k).card : ℤ) = tupleFormula .rootedForest n k ∧
      ((tuples .fixedFirstRoot n k).card : ℤ) = tupleFormula .fixedFirstRoot n k ∧
      (tuples .rootedForest n k).card = n * (tuples .fixedFirstRoot n k).card) := by
  sorry

end OMA.S_mo_280443
