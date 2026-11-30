import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3

-- DyadicCore is from @perturbedmuffin’s merged proof of
-- Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R1.H2.R4.H1.
namespace DyadicCore

open Filter

/-- The empty set contains no nontrivial progression. -/
theorem empty_free (k : ℕ) : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hap
  have ht' : t = ∅ := by simpa using ht
  subst ht'
  by_contra hk
  exact Set.not_isAPOfLength_empty (zero_lt_one.trans (not_le.mp hk)) hap

/-- Every admissible cardinality for the interval from 1 to N is at most N. -/
theorem bdd (k N : ℕ) : BddAbove {n | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = n} := by
  refine ⟨N, ?_⟩
  rintro n ⟨S, hS, -, rfl⟩
  simpa using Finset.card_le_card hS

theorem card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ Erdos142.r k N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  exact le_csSup (bdd k N) ⟨S, hS, hf, rfl⟩

theorem r_le_of_forall {k N B : ℕ}
    (h : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree k → S.card ≤ B) :
    Erdos142.r k N ≤ B := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine csSup_le ⟨0, ∅, Finset.empty_subset _, empty_free k, rfl⟩ ?_
  rintro n ⟨S, hS, hf, rfl⟩
  exact h S hS hf

theorem r_mono (k : ℕ) {N M : ℕ} (h : N ≤ M) : Erdos142.r k N ≤ Erdos142.r k M :=
  r_le_of_forall fun _ hS hf => card_le_r (hS.trans (Finset.Icc_subset_Icc_right h)) hf

/-- The dyadic sandwich: for N at least 2^j0 and 3 there is j at least j0 with N < 2^j, 2^j at most 2N
and log N at most j. -/
theorem sandwich (k j0 N : ℕ) (hN1 : 2 ^ j0 ≤ N) (hN3 : 3 ≤ N) :
    ∃ j : ℕ, j0 ≤ j ∧ (Erdos142.r k N : ℝ) ≤ (Erdos142.r k (2 ^ j) : ℝ) ∧
      (2 : ℝ) ^ j ≤ 2 * (N : ℝ) ∧ Real.log (N : ℝ) ≤ (j : ℝ) ∧ 0 < Real.log (N : ℝ) := by
  have hNpos : 0 < N := by omega
  obtain ⟨j, hjge, hlt, hle⟩ : ∃ j : ℕ, j0 ≤ j ∧ N < 2 ^ j ∧ 2 ^ j ≤ 2 * N := by
    refine ⟨Nat.log 2 N + 1, ?_, Nat.lt_pow_succ_log_self (by norm_num) N, ?_⟩
    · have h := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hN1
      omega
    · have h := Nat.pow_log_le_self 2 hNpos.ne'
      rw [pow_succ]
      linarith
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hxpos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hjnn : (0 : ℝ) ≤ (j : ℝ) := by positivity
  refine ⟨j, hjge, by exact_mod_cast r_mono k hlt.le, by exact_mod_cast hle, ?_, hxpos⟩
  have h2 : (N : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast hlt
  have h3 := Real.log_lt_log (by linarith) h2
  rw [Real.log_pow] at h3
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hlog2 hjnn]

end DyadicCore

open Erdos142 Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3.H2 := by
  intro k c ε hc hε hdyadic
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp hdyadic
  apply Filter.eventually_atTop.mpr
  refine ⟨max (2 ^ J) 3, fun N hN => ?_⟩
  obtain ⟨j, hj, hmono, hscale, hlog, hpos⟩ := DyadicCore.sandwich k J N
    (le_trans (le_max_left _ _) hN) (le_trans (le_max_right _ _) hN)
  have hpow := Real.rpow_le_rpow hpos.le hlog hε.le
  have hweight := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hpow (neg_nonpos.mpr hc.le))
  exact hmono.trans ((hJ j hj).trans
    (mul_le_mul hscale hweight (Real.exp_pos _).le
      (mul_nonneg (zero_le_two) (Nat.cast_nonneg N))))
