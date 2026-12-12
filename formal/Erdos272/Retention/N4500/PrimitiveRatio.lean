module

public import Erdos272.Retention.N6500.RowHall

@[expose] public section
namespace JSP233.PrimitiveRatio
open PrimorialRatio39 RowSupply
set_option autoImplicit false

private theorem four {m : ℕ} (hi : m<2310) :
    8*m ≤ 35*Nat.totient m := by
  have h := (uniform_omega_and_ratio m 4 (by
    norm_num [Primorial, Finset.prod_range_succ, prime_at_seed_nat, SeedPrime]
    exact hi)).2 _ le_rfl
  norm_num [Ratio, Finset.prod_range_succ, prime_at_seed_nat, SeedPrime] at h
  exact_mod_cast (show 8*(m:ℝ) ≤ 35*(Nat.totient m:ℝ) by linarith only [h])

private theorem ratio {r : ℕ} (lo : 8≤r) (hi : r<5000) (ne : r≠10) (free : ¬6∣r) :
    31*r+100≤100*Nat.totient r ∧ (6∣r+1 → 62*r+100≤100*Nat.totient r) := by
  by_cases low : r<56
  · have ok : ∀ i∈Finset.Ico 8 56, i≠10 → ¬6∣i →
        31*i+100≤100*Nat.totient i ∧ (6∣i+1 → 62*i+100≤100*Nat.totient i) := by decide +kernel
    exact ok _ (Finset.mem_Ico.mpr ⟨lo,low⟩) ne free
  constructor
  · by_cases ev : 2∣r
    · have z := CoreSupply94488.medium_totient_ratio (by omega : 3*r<30030)
      have cop := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by omega : ¬3∣r)
      rw [Nat.totient_mul cop,Nat.totient_prime (by decide : Nat.Prime 3)] at z
      by_cases large : 770≤r
      · omega
      have small := four (by omega : 3*r<2310)
      rw [Nat.totient_mul cop,Nat.totient_prime (by decide : Nat.Prime 3)] at small
      omega
    · have z := CoreSupply94488.medium_totient_ratio (by omega : 2*r<30030)
      have cop := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr ev
      rw [Nat.totient_mul cop,Nat.totient_prime (by decide : Nat.Prime 2)] at z
      omega
  · intro double
    have p := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (by omega : ¬2∣r)
    have q := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by omega : ¬3∣r)
    have cop : Nat.Coprime 6 r := Nat.coprime_mul_iff_left.mpr (show Nat.Coprime 2 r ∧ Nat.Coprime 3 r from ⟨p,q⟩)
    have h := CoreSupply94488.medium_totient_ratio (by omega : 6*r<30030)
    rw [Nat.totient_mul cop,show Nat.totient 6=2 by decide] at h
    by_cases large : 385≤r
    · omega
    have small := four (by omega : 6*r<2310)
    rw [Nat.totient_mul cop,show Nat.totient 6=2 by decide] at small
    omega

structure AtRoot (N c L R : ℕ) : Prop where
  left : 625*L≤127*N
  width : 1000*(L+(N-R))≤343*N
  gap : 8*L+(N-R)≤N+7*c
  topN : N<5000
  reach : 3*(N-R)+c≤N
  corner : 6*L≤N ∨ 3*L≤4*c

theorem AtRoot.bounds {N c L R d : ℕ} (g : AtRoot N c L R) (hc : c<L) (rn : R≤N)
    (hd : 0<d) (hs : d≤L-c) : 8≤(R-c)/d ∧ 100*L≤31*(R-c-d) := by
  obtain ⟨left,width,gap,_,_,_⟩ := g
  rw [Nat.le_div_iff_mul_le hd]
  omega

theorem AtRoot.prefix {N c L R : ℕ} (g : AtRoot N c L R) (hc : c<L) (lr : L≤R) (rn : R≤N)
    (d h m : ℕ) (hd : 0<d) (hs : d≤L-c) (hmR : R<c+m*d) (hmN : c+m*d≤N)
    (half : R+c<2*(c+h*d)) : ∃ j, L≤c+j*d ∧ j≤h ∧ Nat.Coprime j m := by
  have reach := g.reach
  have gap := g.gap
  obtain ⟨j,l,u,cop⟩ := third (N:=N-c) (c:=0) (L:=L-c) (R:=R-c) (m:=m) (h:=h)
    (by omega) (by omega) (by omega) (by omega) hd (by omega) (by omega) (by omega) (by omega)
  exact ⟨j,by omega,u,cop⟩

theorem AtRoot.row {N c L R d r : ℕ} (g : AtRoot N c L R) (_hi : N<10010)
    (hc : c<L) (rn : R≤N) (hd : 0<d) (hs : d≤L-c)
    (long : (R-c)/d ≤ r) (top : r≤N/d) (free : ¬6∣r) :
    fee ((L-c)/d+1) ((c-1)/d) r ≤ Nat.totient r := by
  obtain ⟨lo,room⟩ := g.bounds hc rn hd hs
  have length : 100*L < 31*(r*d) := by
    have h := (Nat.div_lt_iff_lt_mul hd).mp (show (R-c)/d < r+1 by omega)
    nlinarith only [h,room,show R-c-d+d=R-c by omega]
  have sum : 100*((L-c)/d+(c-1)/d)<31*r := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le d)
    nlinarith only [length,Nat.div_mul_le_self (L-c) d,Nat.div_mul_le_self (c-1) d,
      show (L-c)+(c-1)≤L by omega]
  have one := (Nat.le_div_iff_mul_le hd).mpr (show 1*d≤L-c by omega)
  by_cases ne : r=10
  · subst r
    have v := (Nat.div_lt_iff_lt_mul hd).mp (show (R-c)/d<11 by omega)
    have w := g.width
    have a := g.left
    have b := g.corner
    have small : L<3*d := by omega
    have bound : (L-c)/d+(c-1)/d<3 := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le d)
      rw [Nat.add_mul]
      have := Nat.div_mul_le_self (L-c) d
      have := Nat.div_mul_le_self (c-1) d
      omega
    rw [show Nat.totient 10=4 by decide]
    unfold fee
    split <;> omega
  obtain ⟨single,double⟩ := ratio (lo.trans long) (top.trans_lt ((Nat.div_le_self ..).trans_lt g.topN)) ne free
  unfold fee
  split
  · next hh => have := double hh; omega
  · omega

#print axioms AtRoot.row
end JSP233.PrimitiveRatio
