import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R3

open Erdos142 Filter Real

private theorem prefixBound {α : Type} [LinearOrder α] (c : α) (f : ℕ → α) :
    ∀ m : ℕ, ∃ b, c ≤ b ∧ ∀ n < m, f n ≤ b
  | 0 => ⟨c, le_rfl, by omega⟩
  | m+1 => by
    obtain ⟨b, hc, hb⟩ := prefixBound c f m
    refine ⟨max b (f m), hc.trans (le_max_left _ _), fun n hn => ?_⟩
    by_cases h : n = m
    · subst n
      exact le_max_right _ _
    · exact (hb n (by omega)).trans (le_max_left _ _)

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R3.H2 := by
  intro k C c ε hC _ _ h
  obtain ⟨M, ht⟩ := Filter.eventually_atTop.1 h
  let w (n : ℕ) := (n : ℝ) * Real.exp (-c * Real.log (n : ℝ) ^ ε)
  obtain ⟨B, hCB, hb⟩ := prefixBound C (fun n => (r k n : ℝ) / w n) M
  refine ⟨B, lt_of_lt_of_le hC hCB, fun n hn => ?_⟩
  have hw : 0 < w n := mul_pos (Nat.cast_pos.mpr (by omega)) (Real.exp_pos _)
  rw [mul_assoc]
  change (r k n : ℝ) ≤ B * w n
  by_cases hm : M ≤ n
  · have htail := ht n hm
    rw [mul_assoc] at htail
    exact htail.trans (mul_le_mul_of_nonneg_right hCB hw.le)
  · exact (div_le_iff₀ hw).mp (hb n (by omega))
