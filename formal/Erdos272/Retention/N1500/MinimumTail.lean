module

public import Erdos272.Counting.N67702.RootedStepTail67702
public import Erdos272.Arithmetic.N158375.MidpointSquare158375

@[expose] public section
namespace JSP233.MinimumTail
open StarCompletion StarResources30 CrossLine30 JointResources31 HarmonicAbel29
open LowSteps32 APGeometry AffineLine30 StaircaseGeometry
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- A class of progressions of length at least four only uses labels
up to one third of the ambient diameter. Keep this cutoff in both tails. -/
theorem label (N : ℕ) (c : ℤ) (F : Finset (Finset ℤ))
    (hground : ∀ S∈F, S⊆Ground N) (hAP : ∀ S∈F, IsAP S)
    (hroot : Rooted F c) (hlarge : ∀ S∈F, 4≤S.card)
    {d : ℤ} (hd : d∈StepLabels F (trueStep c)) : 1≤d ∧ 3*d≤((N-1:ℕ):ℤ) := by
  obtain ⟨S,hS,he⟩ := Finset.mem_image.mp hd
  obtain ⟨hdpos,l,r,hrep⟩ := trueStep_representation (hAP S hS) (hroot S hS)
  rw [he] at hdpos hrep
  have hpointL : c-d*(l:ℤ)∈S := by
    rw [hrep]
    refine Finset.mem_image.mpr ⟨-(l:ℤ),by simp [Window],?_⟩
    dsimp [affine]; ring
  have hpointR : c+d*(r:ℤ)∈S := by
    rw [hrep]
    exact Finset.mem_image.mpr ⟨(r:ℤ),by simp [Window],rfl⟩
  have hbL := hground S hS hpointL
  have hbR := hground S hS hpointR
  rw [StarBoundConcrete30.ground_eq_Icc,Finset.mem_Icc] at hbL hbR
  have hcard : S.card=l+r+1 := by rw [hrep,mapSet_card c d hdpos,window_card]
  have hlen : (3:ℤ)≤(l:ℤ)+(r:ℤ) := by have := hlarge S hS; omega
  have hlenmul : 3*d≤d*((l:ℤ)+(r:ℤ)) := by nlinarith
  have hN : 1≤N := by omega
  have hsub : ((N-1:ℕ):ℤ)=(N:ℤ)-1 := by omega
  constructor
  · omega
  · rw [hsub]
    nlinarith

theorem truncated (m n : ℕ) (hn : m ≤ n) :
    (∑ d ∈ Finset.Icc (m+1) n, (1 : ℝ)/(d : ℝ)^2) ≤ 2/(2*(m : ℝ)+1)-2/(2*(n : ℝ)+1) := by
  induction n, hn using Nat.le_induction with
  | base =>
      rw [Finset.Icc_eq_empty_of_lt (by omega)]
      simp
  | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hh := StarMidpoint158375.half_square_step n
      push_cast
      have he : (2 : ℝ)*((n : ℝ)+1)+1=2*(n : ℝ)+3 := by ring
      rw [he]
      linarith only [ih, hh]

private theorem classes (m n : ℕ) (mn : m≤n/3) (J : Finset ℕ) (a : ℕ→ℝ) (active : ℕ→Prop)
    (L R : ℝ) (hL : 0≤L) (hR : 0≤R) (hJ : J⊆Finset.Icc 1 (n/3))
    (hcount : ∀ d∈J, a d≤(if active d then L*R/(d:ℝ)^2 else 0)+2*(n:ℝ)/(d:ℝ)+1) :
    (∑ d∈J, a d)≤(∑ d∈J.filter (fun d => active d ∧ d≤m), a d)
      +L*R*((2/(2*(m : ℝ)+1)-2/(2*((n/3:ℕ):ℝ)+1)))+2*(n:ℝ)*Harmonic (n/3)+((n/3:ℕ):ℝ) := by
  let low := J.filter (fun d => active d ∧ d≤m)
  let rest := J\low
  let B := rest.filter active
  have hrJ : rest⊆Finset.Icc 1 (n/3) := (Finset.sdiff_subset).trans hJ
  have hB : B⊆Finset.Icc (m+1) (n/3) := by
    intro d hd
    obtain ⟨hdr,hact⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdJ,hdlow⟩ := Finset.mem_sdiff.mp hdr
    obtain ⟨hd1,hdn⟩ := Finset.mem_Icc.mp (hJ hdJ)
    have hd5 : ¬d≤m := by
      intro hh
      exact hdlow (Finset.mem_filter.mpr ⟨hdJ,hact,hh⟩)
    exact Finset.mem_Icc.mpr ⟨by omega,hdn⟩
  have htail : (∑ d∈B, (1:ℝ)/(d:ℝ)^2)≤(2/(2*(m : ℝ)+1)-2/(2*((n/3:ℕ):ℝ)+1)) := by
    calc
      _≤∑ d∈Finset.Icc (m+1) (n/3), (1:ℝ)/(d:ℝ)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hB (by intro d hd hn; positivity)
      _≤(2/(2*(m : ℝ)+1)-2/(2*((n/3:ℕ):ℝ)+1)) := truncated m (n/3) mn
  have hprod : (∑ d∈rest, if active d then L*R/(d:ℝ)^2 else 0)≤L*R*((2/(2*(m : ℝ)+1)-2/(2*((n/3:ℕ):ℝ)+1))) := by
    rw [←Finset.sum_filter]
    change (∑ d∈B, L*R/(d:ℝ)^2)≤L*R*((2/(2*(m : ℝ)+1)-2/(2*((n/3:ℕ):ℝ)+1)))
    have he (d : ℕ) : L*R/(d:ℝ)^2=L*R*((1:ℝ)/(d:ℝ)^2) := by ring
    simp_rw [he]
    rw [←Finset.mul_sum]
    simpa only [one_div,div_eq_mul_inv,one_mul] using
      mul_le_mul_of_nonneg_left htail (mul_nonneg hL hR)
  have hhar : (∑ d∈rest, (1:ℝ)/(d:ℝ))≤Harmonic (n/3) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hrJ (by intro d hd hn; positivity)
  have hlin : (∑ d∈rest, 2*(n:ℝ)/(d:ℝ))≤2*(n:ℝ)*Harmonic (n/3) := by
    have he (d : ℕ) : 2*(n:ℝ)/(d:ℝ)=2*(n:ℝ)*((1:ℝ)/(d:ℝ)) := by ring
    simp_rw [he]
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hhar (by positivity)
  have hcard : (rest.card:ℝ)≤((n/3:ℕ):ℝ) := by
    have hh := Finset.card_le_card hrJ
    have hI : (Finset.Icc 1 (n/3)).card=n/3 := by simp
    rw [hI] at hh
    exact_mod_cast hh
  have hrest := Finset.sum_le_sum (s:=rest) (fun d hd => hcount d (Finset.mem_sdiff.mp hd).1)
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at hrest
  have hpart := Finset.sum_sdiff (f:=a) (Finset.filter_subset (fun d => active d ∧ d≤m) J)
  change (∑ d∈rest,a d)+(∑ d∈low,a d)=∑ d∈J,a d at hpart
  change (∑ d∈J,a d)≤(∑ d∈low,a d)+L*R*((2/(2*(m : ℝ)+1)-2/(2*((n/3:ℕ):ℝ)+1)))+2*(n:ℝ)*Harmonic (n/3)+((n/3:ℕ):ℝ)
  linarith

theorem actual_AP_total (N : ℕ) (lo : 1500≤N) (c : ℤ) (F : Finset (Finset ℤ))
    (hground : ∀ S∈F, S⊆Ground N) (hAP : ∀ S∈F, IsAP S)
    (hroot : Rooted F c) (hlarge : ∀ S∈F, 4≤S.card) (hc : c∈Ground N) :
    (F.card:ℝ)≤(∑ d∈StarMidpoint67702.LowActive 60 c F, ((StepClass F (trueStep c) (d:ℤ)).card:ℝ))
      +(((N-1:ℕ):ℝ)^2/(242))+2*((N-1:ℕ):ℝ)*Harmonic ((N-1)/3)-(2/5)*((N-1:ℕ):ℝ) := by
  have hcI : 1≤c ∧ c≤(N:ℤ) := by
    rw [StarBoundConcrete30.ground_eq_Icc] at hc
    exact Finset.mem_Icc.mp hc
  have hl : (leftCapacity c:ℤ)=c-1 := Int.toNat_of_nonneg (by omega)
  have hr : (rightCapacity N c:ℤ)=(N:ℤ)-c := Int.toNat_of_nonneg (by omega)
  have hcap : leftCapacity c+rightCapacity N c=N-1 := by omega
  have hcapR : (leftCapacity c:ℝ)+(rightCapacity N c:ℝ)=((N-1:ℕ):ℝ) := by exact_mod_cast hcap
  have hJ : NatLabels c F⊆Finset.Icc 1 ((N-1)/3) := by
    intro d hd
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨he1,hen⟩ := label N c F hground hAP hroot hlarge he
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hh := classes 60 (N-1) (by omega) (NatLabels c F)
    (fun d => ((StepClass F (trueStep c) (d:ℤ)).card:ℝ))
    (fun d => (d:ℤ)∈APActiveSteps c F) (leftCapacity c:ℝ) (rightCapacity N c:ℝ)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hJ (by
      intro d hd
      have hdpos : 0<d := by have := (Finset.mem_Icc.mp (hJ hd)).1; omega
      have hb := actual_class_count N c F hground hAP hroot hlarge hc d hdpos
      rw [hcapR] at hb
      by_cases ha : (d:ℤ)∈APActiveSteps c F
      · simpa only [ite_eq_left ha] using hb
      · simpa only [ite_eq_right ha] using hb)
  rw [sum_nat_class_card c F hAP hroot] at hh
  have hp : (leftCapacity c:ℝ)*(rightCapacity N c:ℝ)≤((N-1:ℕ):ℝ)^2/4 := by
    nlinarith [sq_nonneg ((leftCapacity c:ℝ)-(rightCapacity N c:ℝ))]
  let n : ℝ := (N-1:ℕ)
  let t : ℝ := ((N-1)/3:ℕ)
  have lower : (1499:ℝ)≤n := by dsimp only [n]; exact_mod_cast (show 1499≤N-1 by omega)
  have upper : 3*t≤n := by dsimp only [n,t]; exact_mod_cast (show 3*((N-1)/3)≤N-1 by omega)
  have left : (490:ℝ)≤t := by dsimp only [t]; exact_mod_cast (show 490≤(N-1)/3 by omega)
  have sub : 0 ≤ 2/(2*(60:ℝ)+1)-2/(2*t+1) := sub_nonneg.mpr
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [left]))
  have paid := mul_le_mul_of_nonneg_right hp sub
  have cut : (11/15)*n≤n^2/4*(2/(2*t+1)) := by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by linarith only [left] : 0<2*t+1)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right upper (show 0≤n by linarith only [lower]),
      mul_le_mul_of_nonneg_right lower (show 0≤n by linarith only [lower]),lower]
  dsimp only [StarMidpoint67702.LowActive]
  dsimp only [n,t] at left lower upper paid cut
  norm_num only [Nat.cast_ofNat] at hh paid
  linear_combination (norm := ring_nf) hh + paid + cut + upper / 3
  exact le_rfl

#print axioms actual_AP_total
end
end JSP233.MinimumTail
