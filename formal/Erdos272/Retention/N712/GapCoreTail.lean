module

public import Erdos272.Counting.N775.OffsetBudget

public import Erdos272.Retention.N1500.MinimumTail
public import Erdos272.Arithmetic.N1310.Dual1310Harmonic
public import Erdos272.Capacity.N20258.RootHeight20258

@[expose] public section
namespace JSP233.GapCoreTail
open StarCompletion StarResources30 CrossLine30 JointResources31 HarmonicAbel29
open LowSteps32 APGeometry AffineLine30 StaircaseGeometry
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Use the full bounding rectangle for the long steps. For the short
inactive steps one side has height at most one. -/
private theorem rectangle (N : ℕ) (c : ℤ) (F : Finset (Finset ℤ))
    (hground : ∀ S∈F, S⊆Ground N) (hAP : ∀ S∈F, IsAP S)
    (hroot : Rooted F c) (hlarge : ∀ S∈F, 4≤S.card)
    (hc : c∈Ground N) (d : ℕ) (hd : 0<d)
    (side : 9*leftCapacity c≤5*(N-1))
    (skip : ¬((d:ℤ)∈APActiveSteps c F ∧ d≤60)) :
    ((StepClass F (trueStep c) (d:ℤ)).card:ℝ) ≤ ((N-1:ℕ):ℝ)/d +
      (if d≤60 then ((1091/1000)*((N-1:ℕ):ℝ)-8/5*leftCapacity c)/d+1 else 0) +
      (if 60<d then (leftCapacity c:ℝ)*rightCapacity N c/d^2 else 0) := by
  obtain ⟨C,hC,hvalid,hbounds⟩ := actual_class_coordinates N c F hground hAP hroot hlarge hc d hd
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hdZ : (0:ℤ)<d := by exact_mod_cast hd
  have hcard : (StepClass F (trueStep c) (d:ℤ)).card=C.card := by
    rw [←hC,mapFamily_card c (d:ℤ) hdZ,family_card]
  have hl : Height C≤leftCapacity c/d := by
    apply Finset.sup_le
    intro p hp
    exact (Nat.le_div_iff_mul_le hd).mpr (hbounds p hp).1
  have hr : Width C≤rightCapacity N c/d := by
    apply Finset.sup_le
    intro p hp
    exact (Nat.le_div_iff_mul_le hd).mpr (hbounds p hp).2
  have hlm : Height C*d≤leftCapacity c :=
    (Nat.le_div_iff_mul_le hd).mp hl
  have hrm : Width C*d≤rightCapacity N c :=
    (Nat.le_div_iff_mul_le hd).mp hr
  have hlR : (Height C:ℝ)≤(leftCapacity c:ℝ)/(d:ℝ) := by
    apply (le_div_iff₀ hdR).mpr
    exact_mod_cast hlm
  have hrR : (Width C:ℝ)≤(rightCapacity N c:ℝ)/(d:ℝ) := by
    apply (le_div_iff₀ hdR).mpr
    exact_mod_cast hrm
  have hsum : (Height C:ℝ)+(Width C:ℝ)≤
      ((leftCapacity c:ℝ)+(rightCapacity N c:ℝ))/(d:ℝ) := by
    rw [add_div]
    exact add_le_add hlR hrR
  have hcI : 1≤c ∧ c≤(N:ℤ) := by
    rw [StarBoundConcrete30.ground_eq_Icc] at hc
    exact Finset.mem_Icc.mp hc
  have hL : (leftCapacity c:ℤ)=c-1 := Int.toNat_of_nonneg (by omega)
  have hR : (rightCapacity N c:ℤ)=(N:ℤ)-c := Int.toNat_of_nonneg (by omega)
  have cap : (leftCapacity c:ℝ)+rightCapacity N c=((N-1:ℕ):ℝ) := by
    exact_mod_cast (show leftCapacity c + rightCapacity N c=N-1 by omega)
  rw [hcard]
  have hb : (C.card:ℝ)≤(Height C:ℝ)*(Width C:ℝ)+(Height C:ℝ)+(Width C:ℝ) := by
    exact_mod_cast valid_coordinates_card C hvalid
  by_cases small : d≤60
  · rw [ite_eq_left small,ite_eq_right (not_lt.mpr small),add_zero]
    have limit : (9:ℝ)*leftCapacity c≤5*((N-1:ℕ):ℝ) := by exact_mod_cast side
    have ha : (d:ℤ)∉APActiveSteps c F := fun h => skip ⟨h,small⟩
    rw [←add_assoc,←add_div]
    rcases coordinates_thin_of_inactive c d F C hC ha with lt|rt
    · have thin : (Height C:ℝ)≤1 := by exact_mod_cast lt
      have twice := div_le_div_of_nonneg_right (show (2:ℝ)*rightCapacity N c ≤
        ((N-1:ℕ):ℝ)+((1091/1000)*((N-1:ℕ):ℝ)-8/5*leftCapacity c) by
          linarith only [cap,Nat.cast_nonneg (α:=ℝ) (N-1),Nat.cast_nonneg (α:=ℝ) (leftCapacity c)]) hdR.le
      rw [mul_div_assoc] at twice
      linarith only [hb,thin,mul_le_mul_of_nonneg_right thin (Nat.cast_nonneg (α:=ℝ) (Width C)),hrR,twice]
    · have thin : (Width C:ℝ)≤1 := by exact_mod_cast rt
      have twice := div_le_div_of_nonneg_right (show (2:ℝ)*leftCapacity c ≤
        ((N-1:ℕ):ℝ)+((1091/1000)*((N-1:ℕ):ℝ)-8/5*leftCapacity c) by linarith only [limit,Nat.cast_nonneg (α:=ℝ) (N-1)]) hdR.le
      rw [mul_div_assoc] at twice
      linarith only [hb,thin,mul_le_mul_of_nonneg_left thin (Nat.cast_nonneg (α:=ℝ) (Height C)),hlR,twice]
  · rw [ite_eq_right small,ite_eq_left (lt_of_not_ge small),add_zero]
    have hp := mul_le_mul hlR hrR (Nat.cast_nonneg (Width C))
      (div_nonneg (Nat.cast_nonneg (leftCapacity c)) hdR.le)
    rw [div_mul_div_comm,←pow_two] at hp
    rw [cap] at hsum
    linarith only [hb,hp,hsum]

private theorem linear {J : Finset ℕ} {m : ℕ} (sub : J⊆Finset.Icc 1 m) {b : ℝ} (pos : 0≤b) :
    (∑ d∈J,b/(d:ℝ))≤b*Harmonic m := by
  have hh : (∑ d∈J,(1:ℝ)/(d:ℝ))≤Harmonic m :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (by intro d hd hn; positivity)
  simpa only [Finset.mul_sum,←mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left hh pos

theorem small_total (N : ℕ) (c : ℤ) (F : Finset (Finset ℤ))
    (hground : ∀ S∈F, S⊆Ground N) (hAP : ∀ S∈F, IsAP S)
    (hroot : Rooted F c) (hlarge : ∀ S∈F, 4≤S.card) (hc : c∈Ground N) :
    (F.card:ℝ)≤(∑ d∈StarMidpoint67702.LowActive 16 c F, ((StepClass F (trueStep c) (d:ℤ)).card:ℝ))
      +(((N-1:ℕ):ℝ)^2/(66))+2*((N-1:ℕ):ℝ)*Harmonic ((N-1)/3)+(1/3)*((N-1:ℕ):ℝ) := by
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
    obtain ⟨he1,hen⟩ := MinimumTail.label N c F hground hAP hroot hlarge he
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

  let k := (N-1)/3
  let a (d : ℕ) := ((StepClass F (trueStep c) (d:ℤ)).card:ℝ)
  let e := 2*(((N-1:ℕ):ℝ)-(k:ℝ))
  have third : 3*(k:ℝ)≤((N-1:ℕ):ℝ) := by exact_mod_cast (show 3*k≤N-1 by unfold k; omega)
  have pos : 0≤e := by unfold e; linarith only [third,Nat.cast_nonneg (α:=ℝ) k]
  -- The finite class inequality uses the same parameter for length and label
  -- count. Remove the linear difference first, then sum it only up to k.
  have hh := StarMidpoint67702.finite_class_total 16 k (NatLabels c F)
    (fun d => a d-e/(d:ℝ)) (fun d => (d:ℤ)∈APActiveSteps c F)
    (leftCapacity c:ℝ) (rightCapacity N c:ℝ) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hJ (by
      intro d hd
      have hdpos : 0<d := by have := (Finset.mem_Icc.mp (hJ hd)).1; omega
      have hb := actual_class_count N c F hground hAP hroot hlarge hc d hdpos
      rw [hcapR] at hb
      have eq : e/(d:ℝ)+2*(k:ℝ)/d=2*((N-1:ℕ):ℝ)/d := by unfold e; ring
      dsimp only [a]
      by_cases ha : (d:ℤ)∈APActiveSteps c F
      · simp only [ite_eq_left ha] at hb ⊢
        linarith only [hb,eq]
      · simp only [ite_eq_right ha] at hb ⊢
        linarith only [hb,eq])
  have paid := linear hJ pos
  have free : 0≤∑ d∈StarMidpoint67702.LowActive 16 c F,e/(d:ℝ) := by
    apply Finset.sum_nonneg
    intro d _
    positivity
  have hp : (leftCapacity c:ℝ)*(rightCapacity N c:ℝ)≤((N-1:ℕ):ℝ)^2/4 := by
    nlinarith [sq_nonneg ((leftCapacity c:ℝ)-(rightCapacity N c:ℝ))]
  dsimp only [a] at hh
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,sum_nat_class_card c F hAP hroot] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have aligned (dec : DecidablePred fun d : ℕ => (d:ℤ)∈APActiveSteps c F ∧ d≤16) :
      @Finset.filter ℕ (fun d : ℕ => (d:ℤ)∈APActiveSteps c F ∧ d≤16) dec (NatLabels c F) =
        StarMidpoint67702.LowActive 16 c F := by
    ext d
    simp only [StarMidpoint67702.LowActive,Finset.mem_filter]
  rw [aligned] at hh
  dsimp only [e,k] at hh paid free third
  linarith only [hh,paid,free,third,hp]

theorem actual_AP_total (N : ℕ) (lo : 712≤N) (hi : N<724) (c : ℤ) (side : 100*c<54*(N:ℤ)) (F : Finset (Finset ℤ))
    (hground : ∀ S∈F, S⊆Ground N) (hAP : ∀ S∈F, IsAP S)
    (hroot : Rooted F c) (hlarge : ∀ S∈F, 4≤S.card) (hc : c∈Ground N) :
    (F.card:ℝ)≤(∑ d∈StarMidpoint67702.LowActive 60 c F, (((StepClass F (trueStep c) (d:ℤ)).card:ℝ)-OffsetBudget.rebate (leftCapacity c)*leftCapacity c/d))
      +(((N-1:ℕ):ℝ)^2/(242))+(1046/100)*((N-1:ℕ):ℝ)-(749/100)*leftCapacity c+60 := by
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
    obtain ⟨he1,hen⟩ := MinimumTail.label N c F hground hAP hroot hlarge he
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  let a := fun d : ℕ => ((StepClass F (trueStep c) (d:ℤ)).card:ℝ)
  let low := StarMidpoint67702.LowActive 60 c F
  let rest := NatLabels c F \ low
  let n : ℝ := (N-1:ℕ)
  let t : ℝ := ((N-1)/3:ℕ)
  let L : ℝ := leftCapacity c
  let R : ℝ := rightCapacity N c
  have limit : 9*leftCapacity c≤5*(N-1) := by omega
  have pos : 0≤(1091/1000)*n-8/5*L := by
    have sm : 9*L≤5*n := by dsimp only [L,n]; exact_mod_cast limit
    linarith only [sm,show 0≤L by dsimp [L]; positivity]
  have subJ : rest⊆Finset.Icc 1 ((N-1)/3) := Finset.sdiff_subset.trans hJ
  have subA : rest.filter (fun d => d≤60) ⊆ Finset.Icc 1 60 := by
    intro d hd
    obtain ⟨mem,le⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (subJ mem)).1,le⟩
  have subB : rest.filter (fun d => 60<d) ⊆ Finset.Icc (60+1) ((N-1)/3) := by
    intro d hd
    obtain ⟨mem,le⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨le,(Finset.mem_Icc.mp (subJ mem)).2⟩
  have hh : (∑ d∈rest,a d)≤∑ d∈rest,(n/(d:ℝ)+
      (if d≤60 then ((1091/1000)*n-8/5*L)/d+1 else 0)+(if 60<d then L*R/d^2 else 0)) := by
    apply Finset.sum_le_sum
    intro d hd
    have hdpos := (Finset.mem_Icc.mp (subJ hd)).1
    obtain ⟨hdJ,miss⟩ := Finset.mem_sdiff.mp hd
    exact rectangle N c F hground hAP hroot hlarge hc d hdpos limit
      (fun u => miss (Finset.mem_filter.mpr ⟨hdJ,u⟩))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,
    Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  have cnt : ((rest.filter (fun d => d≤60)).card:ℝ)≤60 := by
    exact_mod_cast ((Finset.card_le_card subA).trans (by simp))
  -- The two sums over unused steps can also pay for their common
  -- complement. For an active label reserve the smaller quadratic credit.
  have dis : Disjoint rest low := Finset.sdiff_disjoint
  have lowA : low⊆Finset.Icc 1 60 := by
    intro d hd
    obtain ⟨mem,_,le⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hJ mem)).1,le⟩
  have subJA : rest ∪ low ⊆ Finset.Icc 1 ((N-1)/3) :=
    Finset.union_subset subJ ((Finset.filter_subset _ _).trans hJ)
  have short := (linear (Finset.union_subset subA lowA) pos).trans (mul_le_mul_of_nonneg_left RootHeight20258.harmonic_sixty pos)
  have harm : Harmonic ((N-1)/3) ≤ 607/100 := by
    have pre := Dual1310Harmonic.bound 240 6070 (show (N-1)/3≤240 by omega) (by decide +kernel)
    linarith only [pre]
  have np : 0≤n := Nat.cast_nonneg _
  have long := (linear subJA np).trans (mul_le_mul_of_nonneg_left harm np)
  rw [Finset.sum_union dis] at long
  rw [Finset.sum_union (Disjoint.mono_left (Finset.filter_subset _ _) dis)] at short
  have prod : (∑ d∈rest.filter (fun d => 60<d),L*R/(d:ℝ)^2) ≤ L*R*(2/(2*(60:ℝ)+1)-2/(2*t+1)) := by
    have est := (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => (1:ℝ)/(d:ℝ)^2) subB
      (by intro d hd hn; positivity)).trans (MinimumTail.truncated 60 ((N-1)/3) (by omega))
    simpa only [Finset.mul_sum,←mul_div_assoc,mul_one,Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_left est (show 0≤L*R by dsimp [L,R]; positivity)
  have hpart := Finset.sum_sdiff (f:=a) (show low⊆NatLabels c F from Finset.filter_subset _ _)
  change (∑ d∈rest,a d)+(∑ d∈low,a d)=∑ d∈NatLabels c F,a d at hpart
  dsimp only [a] at hpart
  rw [sum_nat_class_card c F hAP hroot] at hpart
  have hp : (leftCapacity c:ℝ)*(rightCapacity N c:ℝ)≤((N-1:ℕ):ℝ)^2/4 := by
    nlinarith [sq_nonneg ((leftCapacity c:ℝ)-(rightCapacity N c:ℝ))]
  have lower : (711:ℝ)≤n := by dsimp only [n]; exact_mod_cast (show 711≤N-1 by omega)
  have upper : 3*t≤n := by dsimp only [n,t]; exact_mod_cast (show 3*((N-1)/3)≤N-1 by omega)
  have left : (237:ℝ)≤t := by dsimp only [t]; exact_mod_cast (show 237≤(N-1)/3 by omega)
  have sub : 0 ≤ 2/(2*(60:ℝ)+1)-2/(2*t+1) := sub_nonneg.mpr
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [left]))
  have paid := mul_le_mul_of_nonneg_right hp sub
  have cut : (11/15)*n≤n^2/4*(2/(2*t+1)) := by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by linarith only [left] : 0<2*t+1)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right upper (show 0≤n by linarith only [lower]),
      mul_le_mul_of_nonneg_right lower (show 0≤n by linarith only [lower]),lower]
  have saved : (∑ d∈low,OffsetBudget.rebate L*L/(d:ℝ)) ≤
      (∑ d∈low,n/(d:ℝ))+(∑ d∈low,((1091/1000)*n-8/5*L)/(d:ℝ)) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d _
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold OffsetBudget.rebate
    -- The quadratic has maximum 1486.08 at L = 1548/5; n can be 711.
    linarith only [lower,sq_nonneg (L-1548/5)]
  change (F.card:ℝ)≤(∑ d∈low,(a d-OffsetBudget.rebate L*L/(d:ℝ)))+n^2/242+1046/100*n-749/100*L+60
  change (∑ d∈rest,a d)+(∑ d∈low,a d)=(F.card:ℝ) at hpart
  change L*R*_≤n^2/4*_ at paid
  rw [Finset.sum_sub_distrib]
  linarith only [saved,hh,short,long,prod,cnt,hpart,paid,cut,np,show 0≤L from Nat.cast_nonneg _]

#print axioms actual_AP_total
end
end JSP233.GapCoreTail
