module

public import Erdos272.Retention.N6500.RowHall

@[expose] public section
namespace JSP233.EdgeRatio
open PrimorialRatio39 RowSupply
set_option autoImplicit false

private theorem six {m : ℕ} (hi : m<510510) :
    192*m ≤ 1001*Nat.totient m := by
  have h := (uniform_omega_and_ratio m 6 (by
    norm_num [Primorial, Finset.prod_range_succ, prime_at_seed_nat, SeedPrime]
    exact hi)).2 _ le_rfl
  norm_num [Ratio, Finset.prod_range_succ, prime_at_seed_nat, SeedPrime] at h
  exact_mod_cast (show 192*(m:ℝ) ≤ 1001*(Nat.totient m:ℝ) by linarith only [h])

private theorem ratio {r : ℕ} (lo : 8≤r) (hi : r<10010) (free : ¬6∣r) :
    5*r+17≤17*Nat.totient r ∧ (6∣r+1 → 10*r+17≤17*Nat.totient r ∨ 5005≤r ∧ r≤2*Nat.totient r) := by
  by_cases low : r<56
  · have ok : ∀ i∈Finset.Ico 8 56, ¬6∣i →
        5*i+17≤17*Nat.totient i ∧ (6∣i+1 → 10*i+17≤17*Nat.totient i ∨ 5005 ≤ i ∧ i≤2*Nat.totient i) := by decide +kernel
    exact ok _ (Finset.mem_Ico.mpr ⟨lo,low⟩) free
  constructor
  · by_cases ev : 2∣r
    · have z := CoreSupply94488.medium_totient_ratio (by omega : 3*r<30030)
      have cop := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by omega : ¬3∣r)
      rw [Nat.totient_mul cop,Nat.totient_prime (by decide : Nat.Prime 3)] at z
      omega
    · have z := CoreSupply94488.medium_totient_ratio (by omega : 2*r<30030)
      have cop := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr ev
      rw [Nat.totient_mul cop,Nat.totient_prime (by decide : Nat.Prime 2)] at z
      omega
  · intro double
    have p := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (by omega : ¬2∣r)
    have q := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by omega : ¬3∣r)
    have cop : Nat.Coprime 6 r := Nat.coprime_mul_iff_left.mpr (show Nat.Coprime 2 r ∧ Nat.Coprime 3 r from ⟨p,q⟩)
    by_cases small : 6*r<30030
    · have h := CoreSupply94488.medium_totient_ratio small
      rw [Nat.totient_mul cop,show Nat.totient 6=2 by decide] at h
      omega
    have h := six (by omega : 6*r<510510)
    rw [Nat.totient_mul cop,show Nat.totient 6=2 by decide] at h
    omega

structure AtRoot (N c L R : ℕ) : Prop where
  left : 250*L≤49*N
  width : 100*(L+(N-R))≤33*N
  gap : 8*L+(N-R)≤N+7*c
  topN : N<5600

theorem AtRoot.bounds {N c L R d : ℕ} (g : AtRoot N c L R) (hc : c<L) (rn : R≤N)
    (hd : 0<d) (hs : d≤L-c) : 8≤(R-c)/d ∧ 17*L≤5*(R-c-d) := by
  obtain ⟨left,width,gap,_⟩ := g
  rw [Nat.le_div_iff_mul_le hd]
  omega

theorem AtRoot.prefix {N c L R : ℕ} (g : AtRoot N c L R) (hc : c<L) (lr : L≤R) (rn : R≤N)
    (d h m : ℕ) (hd : 0<d) (hs : d≤L-c) (hmR : R<c+m*d) (hmN : c+m*d≤N)
    (half : R+c<2*(c+h*d)) : ∃ j, L≤c+j*d ∧ j≤h ∧ Nat.Coprime j m := by
  obtain ⟨_,width,gap,_⟩ := g
  exact third hc lr (by omega : 3*(R-c)≥2*N) (by omega) hd hs hmR hmN half

theorem AtRoot.row {N c L R d r : ℕ} (g : AtRoot N c L R) (hi : N<10010)
    (hc : c<L) (rn : R≤N) (hd : 0<d) (hs : d≤L-c)
    (long : (R-c)/d ≤ r) (top : r≤N/d) (free : ¬6∣r) :
    fee ((L-c)/d+1) ((c-1)/d) r ≤ Nat.totient r := by
  obtain ⟨lo,room⟩ := g.bounds hc rn hd hs
  obtain ⟨single,double⟩ := ratio (lo.trans long) (top.trans_lt ((Nat.div_le_self ..).trans_lt hi)) free
  have length : 17*L < 5*(r*d) := by
    have h := (Nat.div_lt_iff_lt_mul hd).mp (show (R-c)/d < r+1 by omega)
    nlinarith only [h,room,show R-c-d+d=R-c by omega]
  have sum : 17*((L-c)/d+(c-1)/d)<5*r := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le d)
    nlinarith only [length,Nat.div_mul_le_self (L-c) d,Nat.div_mul_le_self (c-1) d,
      show (L-c)+(c-1)≤L by omega]
  have one := (Nat.le_div_iff_mul_le hd).mpr (show 1*d≤L-c by omega)
  unfold fee
  split
  · next hh =>
      rcases double hh with h|⟨big,bound⟩
      · omega
      · have := g.topN
        have := g.left
        have := Nat.div_le_self (L-c) d
        have := Nat.div_le_self (c-1) d
        omega
  · omega

#print axioms AtRoot.row
end JSP233.EdgeRatio
