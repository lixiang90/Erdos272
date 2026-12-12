module

public import Erdos272.Retention.N11000.SourceSupply

@[expose] public section
namespace JSP233.WeightSupply
open ShortSupplyProfile20258 FringeSupplyProfile
noncomputable section
set_option autoImplicit false

private def estimate : Estimate := ⟨7500,21/2,419/10,0,6,882⟩

/-- A square certificate for a quadratic with the mixed term `-k*L*b`. -/
private theorem quadratic_bound {L b k u v E : ℝ} (hD : 0 < 2*alpha-k^2)
    (hE : (u+k*v)^2+(2*alpha-k^2)*v^2 ≤ 2*(2*alpha-k^2)*E) :
    -E ≤ alpha*L^2-k*L*b+b^2/2-u*L-v*b := by
  have h : 0 ≤ 2*(2*alpha-k^2)*(alpha*L^2-k*L*b+b^2/2-u*L-v*b+E) := by
    calc
      0 ≤ ((2*alpha-k^2)*L-(u+k*v))^2 +
          (2*alpha-k^2)*(b-k*L-v)^2 +
          (2*(2*alpha-k^2)*E-((u+k*v)^2+(2*alpha-k^2)*v^2)) :=
        add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hD.le (sq_nonneg _))) (sub_nonneg.mpr hE)
      _ = _ := by ring
  have hh := nonneg_of_mul_nonneg_right h (show 0 < 2*(2*alpha-k^2) by linarith only [hD])
  linarith only [hh]

private theorem linear_bound (e : Estimate) (o : Objective) (ho : e.valid o) {N L b c : ℝ}
    (hn : e.start ≤ N) (hc : 0 ≤ c) (hcL : c ≤ L) (hp : e.value L b c ≤ e.rate*N+e.offset) :
    o.a*L+o.cWeight*c+o.bWeight*b ≤ o.target*N := by
  obtain ⟨hl,hs,h0,h1⟩ := ho
  have z := quadratic_bound (L := L) (b := b) (k := 0) (u := e.left+o.multiplier*o.a)
    (v := e.right+o.multiplier*o.bWeight) (E := e.margin o)
    (by norm_num [alpha]) (by simpa using h0)
  have endp := quadratic_bound (L := L) (b := b) (k := kappa)
    (u := e.left-e.root+o.multiplier*(o.a+o.cWeight))
    (v := e.right+o.multiplier*o.bWeight) (E := e.margin o) (by norm_num [alpha,kappa]) h1
  have lower : -(e.margin o) ≤ e.value L b c-o.multiplier*(o.a*L+o.cWeight*c+o.bWeight*b) := by
    unfold Estimate.value
    by_cases h : 0 ≤ e.root-kappa*b-o.multiplier*o.cWeight
    · nlinarith only [z,mul_nonneg hc h]
    · nlinarith only [endp,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hcL) (le_of_not_ge h)]
  apply (le_of_mul_le_mul_left _ hl)
  have ht := mul_nonneg hs (sub_nonneg.mpr hn)
  unfold Estimate.margin at lower
  nlinarith only [hp,lower,ht]

structure Bounds (N c L b : ℕ) : Prop where
  prefixLow : 105*(2002*L+1193*b) ≤ 19159*N+105*1810*c
  prefixMid : 30*L+19*b ≤ 3*N+26*c
  prefixHigh : 12*L+4*b ≤ N+11*c
  left : 5000*L≤767*N
  width : 1000*(L+b)≤259*N

theorem of_profile {N c L b : ℕ} (lo : 7500≤N) (hc : c≤L) (left : 5000*L≤767*N) (width : 1000*(L+b)≤259*N)
    (hp : alpha*(L:ℝ)^2-kappa*c*b+(b:ℝ)^2/2 ≤ (21/2)*N+(419/10)*L-6*c+882) :
    Bounds N c L b := by
  have value : estimate.value L b c ≤ estimate.rate*N+estimate.offset := by
    dsimp only [estimate,Estimate.value]
    linarith only [hp]
  have ok : ∀ o∈[prefixLow,prefixMid,prefixHigh],estimate.valid o := by
    intro o h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;>
      norm_num [Estimate.valid,Estimate.margin,estimate,prefixLow,prefixMid,prefixHigh,alpha,kappa]
  have bound (o : Objective) (h : o∈[prefixLow,prefixMid,prefixHigh]) := linear_bound estimate o (ok o h)
    (by dsimp [estimate]; exact_mod_cast lo : estimate.start ≤ N) (Nat.cast_nonneg c)
    (show (c : ℝ) ≤ L by exact_mod_cast hc) value
  refine ⟨?_,?_,?_,left,width⟩
  · have h := bound prefixLow (by simp)
    dsimp only [prefixLow] at h
    exact_mod_cast (show (105 : ℝ)*(2002*L+1193*b) ≤ 19159*N+105*1810*c by linarith only [h])
  · have h := bound prefixMid (by simp)
    dsimp only [prefixMid] at h
    exact_mod_cast (show (30 : ℝ)*L+19*b ≤ 3*N+26*c by linarith only [h])
  · have h := bound prefixHigh (by simp)
    dsimp only [prefixHigh] at h
    exact_mod_cast (show (12 : ℝ)*L+4*b ≤ N+11*c by linarith only [h])

open PrimorialRatio39

private theorem four_ratio {m : ℕ} (hm : m < 2310) :
    8*m ≤ 35*Nat.totient m := by
  have hcut : m < Primorial (4+1) := by
    norm_num [Primorial, Finset.prod_range_succ, prime_at_seed_nat, SeedPrime]
    exact hm
  have hr := (uniform_omega_and_ratio m 4 hcut).2 m le_rfl
  norm_num [Ratio, Finset.prod_range_succ, prime_at_seed_nat, SeedPrime] at hr
  have hn : 8*(m : ℝ) ≤ 35*Nat.totient m := by nlinarith only [hr]
  exact_mod_cast hn

private theorem long_supply {N c L R d u : ℕ} (hN : N < 30030) (hc : c < L)
    (hRN : R ≤ N) (hcR : c ≤ R) (hd : 0 < d) (hs : d ≤ L-c)
    (g : Bounds N c L (N-R)) (hu : (R-c)/d < u) (huN : u ≤ N/d) :
    ((L-c)/d+1)+(c-1)/d+1 ≤ Nat.totient u := by
  let f := ((L-c)/d+1)+(c-1)/d+1
  change f ≤ _
  have hdiff := Nat.sub_add_cancel hRN
  have hroot := Nat.sub_add_cancel hcR
  have hshort : d+c ≤ L := by omega
  have hdf : d*f ≤ L+2*d := by
    have h₁ := Nat.mul_div_le (L-c) d
    have h₂ := Nat.mul_div_le (c-1) d
    have h₃ : (L-c)+(c-1) ≤ L := by omega
    dsimp only [f]
    nlinarith only [h₁,h₂,h₃]
  have hdu := (Nat.div_lt_iff_lt_mul hd).mp hu
  have huNd := (Nat.le_div_iff_mul_le hd).mp huN
  by_contra h
  have hphi := Nat.mul_le_mul_left d (show Nat.totient u+1 ≤ f by omega)
  by_cases h2310 : 2310*d ≤ N
  · have hratio := Nat.mul_le_mul_left d (CoreSupply94488.medium_totient_ratio ((huN.trans (Nat.div_le_self N d)).trans_lt hN))
    nlinarith only [hdf,hphi,hratio,hdu,hroot,hdiff,g.left,g.width,hshort,h2310]
  by_cases h210 : 210*d ≤ N
  · have hu2310 : u < 2310 := by nlinarith only [huNd,h2310,hd]
    have hratio := Nat.mul_le_mul_left d (four_ratio hu2310)
    nlinarith only [hdf,hphi,hratio,hdu,hroot,hdiff,g.left,g.width,hshort,h210]
  by_cases h30 : 30*d ≤ N
  · have hu210 : u < 210 := by nlinarith only [huNd,h210,hd]
    have hratio := Nat.mul_le_mul_left d (CoreSupply142758.small_totient_ratio hu210)
    nlinarith only [hdf,hphi,hratio,hdu,hroot,hdiff,g.left,g.width,hshort,h30]
  · have hu30 : u < 30 := by nlinarith only [huNd,h30,hd]
    have hratio := Nat.mul_le_mul_left d (ActualSupply65968.tiny_totient_ratio hu30)
    nlinarith only [hdf,hphi,hratio,hdu,hroot,hdiff,g.left,g.width,hshort,g.prefixHigh]

private theorem prefix_supply {N c L R d h m : ℕ} (hN : N < 510510) (hc : c < L)
    (hRN : R ≤ N) (hd : 0 < d) (hs : d ≤ L-c) (g : Bounds N c L (N-R))
    (hmR : R < c+m*d) (hmN : c+m*d ≤ N) (hhalf : R+c < 2*(c+h*d)) :
    ∃ j, L ≤ c+j*d ∧ j ≤ h ∧ Nat.Coprime j m := by
  let a := (L-c)/d+1
  let q := 2*a+(m-2*h)
  have hroot := Nat.sub_add_cancel hc.le
  have hdiff := Nat.sub_add_cancel hRN
  have hshort : d+c ≤ L := by omega
  have hmNd : m*d ≤ N := by omega
  have hmN' : m ≤ N := (Nat.le_mul_of_pos_right m hd).trans hmNd
  have ha : d*a ≤ L-c+d := by
    dsimp only [a]
    nlinarith only [Nat.mul_div_le (L-c) d]
  have hmid : d*(m-2*h) ≤ N-R := by
    by_cases hle : 2*h ≤ m
    · have he := congrArg (fun z => d*z) (Nat.sub_add_cancel hle)
      nlinarith only [he,hdiff,hmN,hhalf]
    · simp only [Nat.sub_eq_zero_of_le (by omega : m ≤ 2*h),Nat.mul_zero,Nat.zero_le]
  have hq : d*q+2*c ≤ 2*L+2*d+(N-R) := by
    dsimp only [q]
    nlinarith only [ha,hmid,hroot]
  have hphi : q < Nat.totient m := by
    by_contra hbad
    have hpd := Nat.mul_le_mul_left d (show Nat.totient m ≤ q by omega)
    by_cases h210 : 210*d ≤ N
    · have hr := Nat.mul_le_mul_left d (CoreSupplyFinite3043.totient_ratio hN hmN')
      nlinarith only [hpd,hr,hq,hmR,hdiff,g.prefixLow,h210]
    by_cases h30 : 30*d ≤ N
    · have hm210 : m < 210 := by nlinarith only [hmNd,h210,hd]
      have hr := Nat.mul_le_mul_left d (CoreSupply142758.small_totient_ratio hm210)
      nlinarith only [hpd,hr,hq,hmR,hdiff,g.prefixMid,h30]
    · have hm30 : m < 30 := by nlinarith only [hmNd,h30,hd]
      have hr := Nat.mul_le_mul_left d (ActualSupply65968.tiny_totient_ratio hm30)
      nlinarith only [hpd,hr,hq,hmR,hdiff,g.prefixHigh,hshort]
  have hm : ∃ j, a ≤ j ∧ j ≤ h ∧ Nat.Coprime j m := by
    by_contra hh
    have hbound := CoprimeMiddle36.totient_le_of_no_coprime_middle
      (m := m) (a := a) (h := h) (fun j hja hjh hcop => hh ⟨j,hja,hjh,hcop⟩)
    exact (Nat.not_le_of_gt hphi) hbound
  obtain ⟨j,haj,hjh,hcop⟩ := hm
  have hj : (L-c)/d < j := haj
  have hjd := (Nat.div_lt_iff_lt_mul hd).mp hj
  exact ⟨j,by omega,hjh,hcop⟩

theorem supply {N c L R : ℕ} (hhi : N < 30030)
    (hc : c < L) (hLR : L ≤ R) (hRN : R ≤ N)
    (g : Bounds N c L (N-R)) : ShortSupply20258.AtRoot N c L R := by
  exact ⟨by have hw := g.width; omega,
    fun _ _ hd hs => long_supply (by omega) hc hRN (hc.le.trans hLR) hd hs g,
    fun _ _ _ hd hs => prefix_supply (by omega) hc hRN hd hs g⟩

#print axioms supply
end
end JSP233.WeightSupply
