import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith


/-!
A simple odd prime dividing n must come from a factor of the unitary
divisor sum. Separate the primes supplied by 1 + q^e from those supplied
by the remaining factors. In the first group every positive valuation
v = v_q(p + 1) satisfies 3v < e except for (q,v,p,e) = (3,1,5,2).
For e ≤ 2 the original minimum is already bounded by 2.
-/
-- Credit: @davidNbreslauer

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1


private theorem reciprocal {p q e v : ℕ} (qp : q.Prime) (q2 : q ≠ 2)
    (pp : p.Prime) (p2 : p ≠ 2) (vp : 0 < v)
    (donates : q^v ∣ p+1) (supplied : p ∣ q^e+1) :
    2*v < e ∨ (q=3 ∧ v=1 ∧ p=5 ∧ e=2) := by
  let x := q^v
  have q3 := qp.two_le
  have odd := (pp.odd_of_ne_two p2)
  have evenp : 2 ∣ p+1 := by obtain ⟨k,hk⟩ := odd; omega
  have cop : Nat.Coprime 2 x := ((qp.odd_of_ne_two q2).pow (n:=v)).coprime_two_left
  have both : 2*x ∣ p+1 := cop.mul_dvd_of_dvd_of_dvd evenp donates
  have pbound := Nat.le_of_dvd (Nat.succ_pos p) both
  have qle : q ≤ x := by simpa using Nat.pow_le_pow_right qp.pos vp
  have x3 : 3 ≤ x := by omega
  have ep : v ≤ e := by
    by_contra! h
    have lt : q^e < x := Nat.pow_lt_pow_right qp.one_lt h
    have bound := Nat.le_of_dvd (Nat.succ_pos _) supplied
    omega
  have dx : x ∣ q^e := pow_dvd_pow q ep
  obtain ⟨h,hs⟩ := supplied
  have dh : x ∣ 1+h := by
    apply (Nat.dvd_add_right dx).mp
    have hm := donates.mul_right h
    exact (show (p+1)*h=q^e+(1+h) by nlinarith only [hs]) ▸ hm
  have hbound := Nat.le_of_dvd (by omega : 0 < 1+h) dh
  have pbase : 2*x-1 ≤ p := by omega
  have hbase : x-1 ≤ h := by omega
  have lower := Nat.mul_le_mul pbase hbase
  have eq1 := Nat.sub_add_cancel (show 1 ≤ 2*x by omega)
  have eq2 := Nat.sub_add_cancel (show 1 ≤ x by omega)
  have algebra : (2*x-1)*(x-1) + 3*x=2*x*x+1 := by
    nlinarith only [congrArg (fun z : ℕ => z*(x-1)) eq1,
      congrArg (fun z : ℕ => 2*x*z) eq2,eq2]
  have square : q^(2*v) = x*x := by rw [Nat.mul_comm 2 v,pow_mul,pow_two]
  by_cases higher : 2*v < e
  · exact Or.inl higher
  right
  have upper : q^e ≤ x*x := square ▸ Nat.pow_le_pow_right qp.pos (by omega)
  have xm : x=3 := by
    by_contra neq
    have x4 : 4 ≤ x := by omega
    nlinarith only [algebra,hs,lower,upper,x3,Nat.mul_le_mul_right x x4]
  have qq : q=3 := by omega
  have vv : v=1 := by
    by_contra bad
    have two : 2 ≤ v := by omega
    have h9 := Nat.pow_le_pow_right qp.pos two
    change q^2 ≤ x at h9
    rw [qq] at h9
    omega
  have ee : e=2 := by
    by_contra bad
    have small : e=1 := by omega
    rw [small,pow_one,qq] at hs
    have g := Nat.mul_le_mul (show 5 ≤ p by omega) (show 2 ≤ h by omega)
    omega
  have p5 : p=5 := by
    rw [qq,ee] at hs
    have hv : 2 ≤ h := by omega
    have hp : 5 ≤ p := by omega
    nlinarith only [hs,hv,hp,Nat.mul_le_mul_left p hv]
  exact ⟨qq,vv,p5,ee⟩

private theorem cofactor_price {x p h z : ℕ} (xpos : 0 < x) (factor : x*x*z+1=p*h)
    (d1 : x ∣ p+1) (d2 : x ∣ h+1) :
    ∃ u w c : ℕ, p+1=x*u ∧ h+1=x*w ∧ u+w=x*c ∧ u*w=z+c ∧
      0<u ∧ 0<w ∧ 0<c ∧ x≤z+2 := by
  obtain ⟨u,hu⟩ := d1
  obtain ⟨w,hw⟩ := d2
  have up : 0<u := by
    by_contra! hz
    have zero : u=0 := by omega
    simp [zero] at hu
  have wp : 0<w := by
    by_contra! hz
    have zero : w=0 := by omega
    simp [zero] at hw
  have e0 : (p+1)*(h+1)=x*x*(u*w) := by rw [hu,hw]; ring
  have eq := Nat.eq_of_mul_eq_mul_left xpos (show x*(x*(u*w))=x*(x*z+(u+w)) by
    nlinarith only [e0,hu,hw,factor])
  have div : x ∣ u+w := by
    apply (Nat.dvd_add_right (dvd_mul_right x z)).mp
    rw [←eq]; exact dvd_mul_right .. 
  obtain ⟨c,hc⟩ := div
  rw [hc,←Nat.mul_add] at eq
  have prod := Nat.eq_of_mul_eq_mul_left xpos eq
  have cp : 0<c := by
    by_contra! hzero
    have zero : c=0 := by omega
    rw [zero,Nat.mul_zero] at hc
    omega
  have wu : u+w ≤ u*w+1 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero up.ne'
    obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero wp.ne'
    nlinarith
  have xc : x+c ≤ x*c+1 := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero xpos.ne'
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero cp.ne'
    nlinarith
  exact ⟨u,w,c,hu,hw,hc,prod,up,wp,cp,by omega⟩

private theorem reciprocal_triple {p q e v : ℕ} (qp : q.Prime) (q2 : q ≠ 2)
    (pp : p.Prime) (p2 : p ≠ 2) (vp : 0 < v) (donates : q^v ∣ p+1)
    (supplied : p ∣ q^e+1) : 3*v ≤ e ∨ (q=3 ∧ v=1 ∧ p=5 ∧ e=2) := by
  rcases reciprocal qp q2 pp p2 vp donates supplied with high|except
  · left
    let x := q^v
    let j := e-2*v
    let z := q^j
    have ej : e=2*v+j := by dsimp [j]; omega
    have xp : 0<x := Nat.pow_pos qp.pos
    have qe : q^e=x*x*z := by
      rw [ej,pow_add,Nat.mul_comm 2 v,pow_mul,pow_two]
    obtain ⟨h,hs⟩ := supplied
    have dh : x ∣ h+1 := by
      have dx : x ∣ q^e := pow_dvd_pow q (by omega)
      apply (Nat.dvd_add_right dx).mp
      exact (show (p+1)*h=q^e+(h+1) by nlinarith only [hs]) ▸ donates.mul_right h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,bound⟩ := cofactor_price xp (qe ▸ hs) donates dh
    by_contra! low
    have small : j+1≤v := by dsimp [j]; omega
    have pbound := Nat.pow_le_pow_right qp.pos small
    rw [pow_succ] at pbound
    change z*q ≤ x at pbound
    have zp : q≤z := by
      have ge : 1 ≤ j := by dsimp [j]; omega
      simpa using Nat.pow_le_pow_right qp.pos ge
    have q3 : 3 ≤ q := by have := qp.two_le; omega
    nlinarith only [bound,pbound,zp,q3,Nat.mul_le_mul_left z q3]
  · exact Or.inr except

private theorem reciprocal_strict {p q e v : ℕ} (qp : q.Prime) (q2 : q ≠ 2)
    (pp : p.Prime) (p2 : p ≠ 2) (vp : 0 < v) (donates : q^v ∣ p+1)
    (supplied : p ∣ q^e+1) : 3*v < e ∨ (q=3 ∧ v=1 ∧ p=5 ∧ e=2) := by
  rcases reciprocal_triple qp q2 pp p2 vp donates supplied with ge|except
  · left
    by_contra! le
    have eq : e=3*v := by omega
    let x := q^v
    have x3 : 3 ≤ x := by
      have hq := qp.two_le
      have xv : q ≤ x := by simpa using Nat.pow_le_pow_right qp.pos vp
      omega
    have evenp : 2 ∣ p+1 := by obtain ⟨k,hk⟩ := pp.odd_of_ne_two p2; omega
    have cop : Nat.Coprime 2 x := ((qp.odd_of_ne_two q2).pow (n:=v)).coprime_two_left
    have pbound := Nat.le_of_dvd (Nat.succ_pos p) (cop.mul_dvd_of_dvd_of_dvd evenp donates)
    let y := x-1
    have pred : y+1=x := Nat.sub_add_cancel (by omega)
    have cube : q^e+1=(x+1)*(x*y+1) := by
      rw [eq,Nat.mul_comm 3 v,pow_mul]
      change x^3+1=(x+1)*(x*y+1)
      rw [←pred]; ring
    rw [cube] at supplied
    rcases pp.dvd_mul.mp supplied with bad|hit
    · have h := Nat.le_of_dvd (Nat.succ_pos x) bad
      omega
    · obtain ⟨h,hs⟩ := hit
      have dh : x ∣ h+1 := by
        apply (Nat.dvd_add_right (dvd_mul_right x y)).mp
        exact (show (p+1)*h=x*y+(h+1) by nlinarith only [hs]) ▸ donates.mul_right h
      have hb := Nat.le_of_dvd (Nat.succ_pos h) dh
      have hbase : y ≤ h := by omega
      have yp : 2 ≤ y := by omega
      have pb : x+2 ≤ p := by omega
      have lower := Nat.mul_le_mul pb hbase
      nlinarith only [lower,hs,yp]
  · exact Or.inr except


/-- Contributions from the reciprocal factor, restricted by the valuation bound. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    4 ≤ S.card → ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
    let e := n.factorization q
    let X := 1 + q ^ e
    ∑ p ∈ X.primeFactors.filter (fun p =>
      p ≠ 2 ∧ n.factorization p = 1 ∧ 3 * (p + 1).factorization q < e),
      (p + 1).factorization q ≤ B

/-- Contributions from the product of the remaining prime-power factors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    4 ≤ S.card → ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
    let Y := ∏ r ∈ n.primeFactors.erase q, (1 + r ^ n.factorization r)
    ∑ p ∈ Y.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (p + 1).factorization q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R1.H2 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max 2 (A + B), ?_⟩
  intro n hn evenN binary
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  dsimp only
  intro cards q hq eq2 _ _ _
  obtain ⟨qm, q2, _⟩ := Finset.mem_filter.mp hq
  let e := n.factorization q
  let X := 1 + q ^ e
  let Y := ∏ r ∈ n.primeFactors.erase q, (1 + r ^ n.factorization r)
  let w := fun p : ℕ => (p + 1).factorization q
  let I := X.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 3 * w p < e)
  let J := Y.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  change min e (∑ p ∈ S, w p) ≤ max 2 (A + B)
  by_cases small : e ≤ 2
  · exact (min_le_left ..).trans (small.trans (le_max_left ..))
  have bal : X * Y = 2 * n := calc
    _ = ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) :=
      Finset.mul_prod_erase _ _ qm
    _ = _ := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne').symm.trans
      (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  have y0 : Y ≠ 0 := by
    intro hy
    rw [hy, mul_zero] at bal
    have := hn.2
    omega
  have x0 : X ≠ 0 := by dsimp [X]; omega
  have subI : S.filter (fun p => p ∣ X) ⊆ I := by
    intro p hp
    obtain ⟨ps, px⟩ := Finset.mem_filter.mp hp
    obtain ⟨pm, p2, simple⟩ := Finset.mem_filter.mp ps
    have pp := Nat.prime_of_mem_primeFactors pm
    refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp, px, x0⟩, p2, simple, ?_⟩
    by_cases v0 : w p = 0
    · omega
    have sup : p ∣ q ^ e + 1 := by simpa [X, Nat.add_comm] using px
    rcases reciprocal_strict (Nat.prime_of_mem_primeFactors qm) q2 pp p2
      (Nat.pos_of_ne_zero v0) (Nat.ordProj_dvd (p + 1) q) sup with h | ⟨_, _, _, he⟩
    · exact h
    · omega
  have subJ : S.filter (fun p => ¬ p ∣ X) ⊆ J := by
    intro p hp
    obtain ⟨ps, px⟩ := Finset.mem_filter.mp hp
    obtain ⟨pm, p2, simple⟩ := Finset.mem_filter.mp ps
    have pp := Nat.prime_of_mem_primeFactors pm
    have pd : p ∣ X * Y := bal ▸ (Nat.dvd_of_mem_primeFactors pm).mul_left 2
    have py := (pp.dvd_mul.mp pd).resolve_left px
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp, py, y0⟩, p2, simple⟩
  have ia : ∑ p ∈ I, w p ≤ A := ha n hn evenN binary cards q qm q2 eq2
  have jb : ∑ p ∈ J, w p ≤ B := hb n hn evenN binary cards q qm q2 eq2
  have si : ∑ p ∈ S.filter (fun p => p ∣ X), w p ≤ A :=
    (Finset.sum_le_sum_of_subset subI).trans ia
  have sj : ∑ p ∈ S.filter (fun p => ¬ p ∣ X), w p ≤ B :=
    (Finset.sum_le_sum_of_subset subJ).trans jb
  apply (min_le_right ..).trans
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ∣ X)]
  exact (Nat.add_le_add si sj).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1
