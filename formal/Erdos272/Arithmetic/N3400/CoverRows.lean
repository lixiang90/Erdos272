module

public import Erdos272.Retention.N6500.RowHall

@[expose] public section
namespace JSP233.CoverRows
open Nat (totient)
set_option autoImplicit false

private theorem odd {r : ℕ} (hi : r<5000) (h : ¬2∣r) : 32*r≤77*totient r := by
  have z := CoreSupply94488.medium_totient_ratio (by omega : 2*r<30030)
  have cop := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr h
  rw [Nat.totient_mul cop,Nat.totient_prime (by decide : Nat.Prime 2)] at z
  omega

private theorem three {r : ℕ} (hi : r<5000) (h : ¬3∣r) : 24*r≤77*totient r := by
  have z := CoreSupply94488.medium_totient_ratio (by omega : 3*r<30030)
  have cop := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h
  rw [Nat.totient_mul cop,Nat.totient_prime (by decide : Nat.Prime 3)] at z
  omega

private theorem six {r : ℕ} (hi : r<5000) (h : r%6=1 ∨ r%6=5) : 48*r≤77*totient r := by
  have p := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (by omega : ¬2∣r)
  have q := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by omega : ¬3∣r)
  have cop : Nat.Coprime 6 r := Nat.coprime_mul_iff_left.mpr (show Nat.Coprime 2 r ∧ Nat.Coprime 3 r from ⟨p,q⟩)
  have z := CoreSupply94488.medium_totient_ratio (by omega : 6*r<30030)
  rw [Nat.totient_mul cop,show totient 6=2 by decide] at z
  omega

open PrimorialRatio39

private theorem free {r : ℕ} (hi : r<30030) (h : ¬5∣r) : 240*r≤1001*totient r := by
  have lim : 5*r < Primorial (6+1) := by
    norm_num [Primorial,Finset.prod_range_succ,prime_at_seed_nat,SeedPrime]
    omega
  have z := (uniform_omega_and_ratio (5*r) 6 lim).2 _ le_rfl
  have cop := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h
  rw [Nat.totient_mul cop,Nat.totient_prime (by decide : Nat.Prime 5)] at z
  norm_num [Ratio,Finset.prod_range_succ,prime_at_seed_nat,SeedPrime] at z
  exact_mod_cast (show 240*(r:ℝ)≤1001*(totient r:ℝ) by linarith only [z])

private theorem odd5 {r : ℕ} (hi : r<5000) (a : ¬2∣r) (b : ¬5∣r) :
    480*r≤1001*totient r := by
  have z := free (by omega : 2*r<30030) (by omega)
  have cop := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr a
  rw [Nat.totient_mul cop,Nat.totient_prime (by decide : Nat.Prime 2)] at z
  omega

private theorem three5 {r : ℕ} (hi : r<5000) (a : ¬3∣r) (b : ¬5∣r) :
    360*r≤1001*totient r := by
  have z := free (by omega : 3*r<30030) (by omega)
  have cop := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr a
  rw [Nat.totient_mul cop,Nat.totient_prime (by decide : Nat.Prime 3)] at z
  omega

private theorem six5 {r : ℕ} (hi : r<5000) (a : r%6=1 ∨ r%6=5) (b : ¬5∣r) :
    720*r≤1001*totient r := by
  have p := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (by omega : ¬2∣r)
  have q := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by omega : ¬3∣r)
  have cop : Nat.Coprime 6 r := Nat.coprime_mul_iff_left.mpr (show Nat.Coprime 2 r ∧ Nat.Coprime 3 r from ⟨p,q⟩)
  have z := free (by omega : 6*r<30030) (by omega)
  rw [Nat.totient_mul cop,show totient 6=2 by decide] at z
  omega

private abbrev Fits (m u : ℕ) : Prop :=
  u≤totient m ∨ 2*u≤totient m+totient (m-1) ∨
  3*u≤totient m+totient (m-1)+totient (m-2) ∨
  4*u≤totient m+totient (m-1)+totient (m-2)+totient (m-3) ∨
  8≤m ∧ 6*u≤totient m+totient (m-1)+totient (m-2)+totient (m-3)+totient (m-4)+totient (m-5)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem small : ∀ m∈Finset.Ico 7 110, Fits m ((87*m+199)/200) := by decide +kernel

private theorem fits {m u : ℕ} (low : 7≤m) (high : m<5000) (bill : 200*u<87*m+200) :
    Fits m u := by
  by_cases big : 110≤m
  · rcases show m%6=1 ∨ m%6=5 ∨ m%6=0 ∨ m%6=2 ∨ m%6=3 ∨ m%6=4 by omega with h|h|h|h|h|h
    · left; have := six high (Or.inl h); omega
    · left; have := six high (Or.inr h); omega
    · by_cases bad : 5∣m-1
      · right; right; right; right
        refine ⟨by omega,?_⟩
        have := free (by omega : m<30030) (by omega)
        have := six (by omega : m-1<5000) (by omega)
        have := three5 (by omega : m-2<5000) (by omega) (by omega)
        have := odd5 (by omega : m-3<5000) (by omega) (by omega)
        have := three5 (by omega : m-4<5000) (by omega) (by omega)
        have := six5 (by omega : m-5<5000) (by omega) (by omega)
        omega
      · right; left
        have := CoreSupply94488.medium_totient_ratio (by omega : m<30030)
        have := six5 (by omega : m-1<5000) (by omega) bad
        omega
    · right; left
      have := three high (by omega)
      have := six (by omega : m-1<5000) (by omega)
      omega
    · right; right; left
      have := odd high (by omega)
      have := three (by omega : m-1<5000) (by omega)
      have := six (by omega : m-2<5000) (by omega)
      omega
    · right; right; right; left
      by_cases bad : 5∣m-3
      · have := three5 high (by omega) (by omega)
        have := odd5 (by omega : m-1<5000) (by omega) (by omega)
        have := three5 (by omega : m-2<5000) (by omega) (by omega)
        have := six (by omega : m-3<5000) (by omega)
        omega
      · have := three high (by omega)
        have := odd (by omega : m-1<5000) (by omega)
        have := three (by omega : m-2<5000) (by omega)
        have := six5 (by omega : m-3<5000) (by omega) bad
        by_cases f : 5∣m
        · have := odd5 (by omega : m-1<5000) (by omega) (by omega)
          omega
        · have := three5 high (by omega) f
          omega
  · have h := small m (Finset.mem_Ico.mpr ⟨low,by omega⟩)
    unfold Fits at *
    omega

private theorem batch {m u : ℕ} (low : 7≤m) (high : m<5000) (bill : 200*u<87*m+200) :
    ∃ j, 2≤j ∧ j<m ∧ (m-j)*u ≤ ∑ i∈Finset.Ioc j m, totient i := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 6≤m by omega)
  have h := fits low high bill
  rw [show 6+a=a+6 by omega] at h ⊢
  unfold Fits at h
  simp only [show a+6-1=a+5 by omega,
    show a+6-2=a+4 by omega,
    show a+6-3=a+3 by omega,
    show a+6-4=a+2 by omega,
    show a+6-5=a+1 by omega] at h
  rcases h with h|h|h|h|⟨b,h⟩
  · refine ⟨a+5,by omega,by omega,?_⟩
    rw [show a+6-(a+5)=1 by omega,
      Nat.Ioc_succ_singleton,Finset.sum_singleton]
    simp only [Nat.add_assoc,Nat.reduceAdd]
    omega
  · refine ⟨a+4,by omega,by omega,?_⟩
    rw [show a+6-(a+4)=2 by omega,
      Finset.sum_Ioc_succ_top (by omega : a+4≤a+5),
      Nat.Ioc_succ_singleton,Finset.sum_singleton]
    simp only [Nat.add_assoc,Nat.reduceAdd]
    omega
  · refine ⟨a+3,by omega,by omega,?_⟩
    rw [show a+6-(a+3)=3 by omega,
      Finset.sum_Ioc_succ_top (by omega : a+3≤a+5),
      Finset.sum_Ioc_succ_top (by omega : a+3≤a+4),
      Nat.Ioc_succ_singleton,Finset.sum_singleton]
    simp only [Nat.add_assoc,Nat.reduceAdd]
    omega
  · refine ⟨a+2,by omega,by omega,?_⟩
    rw [show a+6-(a+2)=4 by omega,
      Finset.sum_Ioc_succ_top (by omega : a+2≤a+5),
      Finset.sum_Ioc_succ_top (by omega : a+2≤a+4),
      Finset.sum_Ioc_succ_top (by omega : a+2≤a+3),
      Nat.Ioc_succ_singleton,Finset.sum_singleton]
    simp only [Nat.add_assoc,Nat.reduceAdd]
    omega
  · refine ⟨a,by omega,by omega,?_⟩
    rw [show a+6-(a)=6 by omega,
      Finset.sum_Ioc_succ_top (by omega : a≤a+5),
      Finset.sum_Ioc_succ_top (by omega : a≤a+4),
      Finset.sum_Ioc_succ_top (by omega : a≤a+3),
      Finset.sum_Ioc_succ_top (by omega : a≤a+2),
      Finset.sum_Ioc_succ_top (by omega : a≤a+1),
      Nat.Ioc_succ_singleton,Finset.sum_singleton]
    simp only [Nat.add_assoc,Nat.reduceAdd]
    omega

/-- Pool the final up to six rows, then repeat until the cut crosses B. -/
theorem suffix {M B u : ℕ} (lo : 6≤B) (high : M<5000) (bill : 200*u<87*(B+1)+200) :
    ∃ y, 2≤y ∧ y≤B ∧ (M-y)*u ≤ ∑ i∈Finset.Ioc y M, totient i := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hm : M≤B
    · exact ⟨B,by omega,le_rfl,by rw [Nat.sub_eq_zero_of_le hm,zero_mul]; exact Nat.zero_le _⟩
    obtain ⟨j,l,r,w⟩ := batch (by omega : 7≤M) high (by omega : 200*u<87*M+200)
    by_cases hj : j≤B
    · exact ⟨j,l,hj,w⟩
    obtain ⟨y,yl,yb,z⟩ := ih j r (by omega)
    refine ⟨y,yl,yb,?_⟩
    rw [←Finset.sum_Ioc_consecutive totient (by omega : y≤j) r.le,
      show M-y=(j-y)+(M-j) by omega, Nat.add_mul]
    exact Nat.add_le_add z w

#print axioms suffix
end JSP233.CoverRows
