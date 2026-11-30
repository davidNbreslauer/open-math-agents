import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H1_R4



private theorem countFactors (d all core support : List Nat) (P Q : Nat → Bool)
    (sub : d.Sublist all) (perm : all.Perm (core ++ support))
    (onFactors : ∀ x ∈ d, P x = true ↔ Q x = true)
    (weaker : ∀ x ∈ core, Q x = true → P x = true) :
    d.countP P ≤ core.countP P + support.countP Q := by
  rw [List.countP_congr onFactors]
  have h := sub.countP_le (p := Q)
  rw [perm.countP_eq Q, List.countP_append] at h
  have := List.countP_mono_left weaker
  omega


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H1_R4.H1 := by
  intro c a hcodd ha S hS
  dsimp only
  intro heq
  -- The divisibility argument is from @parker-spec’s merged PR #77465,
  -- Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R1.H2.R2.H1.
  have hc0 : c ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hcodd
  have h2notc : ¬ 2 ∣ c := by
    intro h2; obtain ⟨k, rfl⟩ := hcodd; omega
  have hb_ne : 2 ^ a * c ≠ 0 := by positivity
  have h2mem : 2 ∈ (2 ^ a * c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c, hb_ne⟩
  have hb_fac2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd h2notc, add_zero]
  have hdvd_u : 1 + 2 ^ a ∣ ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) := by
    have hmem_dvd := Finset.dvd_prod_of_mem (fun p => 1 + p ^ (2 ^ a * c).factorization p) h2mem
    rwa [hb_fac2] at hmem_dvd
  have hdvd_rhs : 2 ^ a + 1 ∣ 2 ^ (a + 1) * (c * (∏ p ∈ S, p)) := by
    have hrw : 2 ^ (a + 1) * (c * (∏ p ∈ S, p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
      rw [pow_succ']; ring
    rw [hrw, ← heq, add_comm]
    exact dvd_mul_of_dvd_left hdvd_u _
  have hodd : Odd (2 ^ a + 1) := by
    obtain ⟨k, hk⟩ := dvd_pow_self (2 : ℕ) (by omega : a ≠ 0)
    exact ⟨k, by omega⟩
  have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) :=
    (Nat.coprime_two_right.mpr hodd).pow_right _

  let D := 2 ^ a + 1
  let U := ∏ p ∈ S, p
  have hd : D ∣ c * U := hcop.dvd_of_dvd_mul_left hdvd_rhs
  have hu : U ≠ 0 := (Finset.prod_pos (fun p hp => (hS p hp).1.pos)).ne'
  have hs : S.toList.Perm U.primeFactorsList :=
    Nat.primeFactorsList_unique S.prod_toList (fun p hp => (hS p (Finset.mem_toList.mp hp)).1)
  have hall := (Nat.perm_primeFactorsList_mul hc0 hu).trans
    (List.Perm.append_left c.primeFactorsList hs.symm)
  let P (p : ℕ) := decide (p % 24 = 1)
  let Q (p : ℕ) := decide (p % 24 = 1 ∧ p ∣ D)
  have hcount := countFactors D.primeFactorsList (c * U).primeFactorsList
    c.primeFactorsList S.toList P Q
    (Nat.primeFactorsList_sublist_of_dvd hd (mul_ne_zero hc0 hu)) hall
    (by intro p hp; simp [P, Q, Nat.dvd_of_mem_primeFactorsList hp])
    (by intro p _ h; exact decide_eq_true (of_decide_eq_true h).1)
  have hcard : (S.filter (fun p => p % 24 = 1 ∧ p ∣ D)).card = S.toList.countP Q := by
    simpa only [Finset.toList_toFinset] using
      (S.nodup_toList.card_eq_countP (P := fun p => p % 24 = 1 ∧ p ∣ D))
  rw [← hcard] at hcount
  exact hcount
