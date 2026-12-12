module

public import Erdos272.Retention.N6500.RowHall

@[expose] public section
namespace JSP233.IntervalRows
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

private abbrev Fits (m u : ℕ) : Prop :=
  u≤totient m ∨ 2*u≤totient m+totient (m-1) ∨
  3*u≤totient m+totient (m-1)+totient (m-2) ∨
  4*u≤totient m+totient (m-1)+totient (m-2)+totient (m-3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem small : ∀ m∈Finset.Ico 9 72, Fits m ((37*m+199)/100) := by decide +kernel

private theorem fits {m u : ℕ} (low : 9≤m) (high : m<5000) (bill : 100*u<37*m+200) :
    Fits m u := by
  by_cases big : 72≤m
  · rcases show m%6=1 ∨ m%6=5 ∨ m%6=0 ∨ m%6=2 ∨ m%6=3 ∨ m%6=4 by omega with h|h|h|h|h|h
    · left; have := six high (Or.inl h); omega
    · left; have := six high (Or.inr h); omega
    · right; left
      have := CoreSupply94488.medium_totient_ratio (by omega : m<30030)
      have := six (by omega : m-1<5000) (by omega)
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
    · right; right; right
      have := three high (by omega)
      have := odd (by omega : m-1<5000) (by omega)
      have := three (by omega : m-2<5000) (by omega)
      have := six (by omega : m-3<5000) (by omega)
      omega
  · have h := small m (Finset.mem_Ico.mpr ⟨low,by omega⟩)
    unfold Fits at *
    omega

private theorem batch {m u : ℕ} (low : 9≤m) (high : m<5000) (bill : 100*u<37*m+200) :
    ∃ j, 2≤j ∧ j<m ∧ (m-j)*u ≤ ∑ i∈Finset.Ioc j m, totient i := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 4≤m by omega)
  have h := fits low high bill
  rw [show 4+a=a+4 by omega] at h ⊢
  unfold Fits at h
  simp only [show a+4-1=a+3 by omega,show a+4-2=a+2 by omega,show a+4-3=a+1 by omega] at h
  rcases h with h|h|h|h
  · refine ⟨a+3,by omega,by omega,?_⟩
    rw [show a+4-(a+3)=1 by omega, Nat.Ioc_succ_singleton,Finset.sum_singleton]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega
  · refine ⟨a+2,by omega,by omega,?_⟩
    rw [show a+4-(a+2)=2 by omega, Finset.sum_Ioc_succ_top (by omega : a+2≤a+3),
      Nat.Ioc_succ_singleton,Finset.sum_singleton]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega
  · refine ⟨a+1,by omega,by omega,?_⟩
    rw [show a+4-(a+1)=3 by omega, Finset.sum_Ioc_succ_top (by omega : a+1≤a+3),
      Finset.sum_Ioc_succ_top (by omega : a+1≤a+2),Nat.Ioc_succ_singleton,Finset.sum_singleton]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega
  · refine ⟨a,by omega,by omega,?_⟩
    rw [show a+4-a=4 by omega, Finset.sum_Ioc_succ_top (by omega : a≤a+3),
      Finset.sum_Ioc_succ_top (by omega : a≤a+2), Finset.sum_Ioc_succ_top (by omega : a≤a+1),
      Nat.Ioc_succ_singleton,Finset.sum_singleton]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega

/-- Pool the final one to four rows, then repeat until the cut crosses B. -/
theorem suffix {M B u : ℕ} (lo : 8≤B) (high : M<5000) (bill : 100*u<37*(B+1)+200) :
    ∃ y, 2≤y ∧ y≤B ∧ (M-y)*u ≤ ∑ i∈Finset.Ioc y M, totient i := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hm : M≤B
    · exact ⟨B,by omega,le_rfl,by rw [Nat.sub_eq_zero_of_le hm,zero_mul]; exact Nat.zero_le _⟩
    obtain ⟨j,l,r,w⟩ := batch (by omega : 9≤M) high (by omega : 100*u<37*M+200)
    by_cases hj : j≤B
    · exact ⟨j,l,hj,w⟩
    obtain ⟨y,yl,yb,z⟩ := ih j r (by omega)
    refine ⟨y,yl,yb,?_⟩
    rw [←Finset.sum_Ioc_consecutive totient (by omega : y≤j) r.le,
      show M-y=(j-y)+(M-j) by omega, Nat.add_mul]
    exact Nat.add_le_add z w

#print axioms suffix
end JSP233.IntervalRows
