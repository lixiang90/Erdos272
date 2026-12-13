module

public import Erdos272.Retention.N950.MarginStar
public import Erdos272.Arithmetic.N1310.Dual1310Harmonic
public import Erdos272.Counting.N1200.DescentWitness
public import Erdos272.Arithmetic.CompletePool126
public import Erdos272.Arithmetic.EndpointEval131
public import Erdos272.Arithmetic.PairHyperbolaExact131
public import Erdos272.Arithmetic.PrefixSuper127

@[expose] public section
namespace JSP233.MarginStart
open StarCompletion APGeometry DenseDeletion40 HarmonicAbel29
open FamilyReflect43 OutsideEnvelope43 Reflect37 WitnessInterval43 CrossGap20258
open InitialPreparation109474 HarmonicLog55 RestrictedWitness44
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open DescentWitness Straddling47 OneSided47 NonIntervalAP47

open RootedIntervals46 ResiduePool46 ResidueRoot47

/-- A rooted interval with the root as an endpoint can be encoded by
one site, whether it lies to the left or to the right. -/
private theorem at_end {N : ℕ} {F : Finset (Finset ℤ)} (law : Legal (Ground N) F) (c : ℤ) :
    (RootedIntervals F c).card ≤ (StraddledIntervals F c).card+N := by
  let f (x : ℤ) := Finset.Icc (min x c) (max x c)
  have sub : RootedIntervals F c\StraddledIntervals F c⊆(Ground N).image f := by
    intro S hs
    have hc := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).2.1
    rcases actual_boundary_endpoints law.1 hs with ⟨x,h,rfl⟩|⟨x,h,rfl⟩
    · have m := (Finset.mem_Icc.mp hc).1
      exact Finset.mem_image.mpr ⟨x,h,by simp [f,min_eq_left m,max_eq_right m]⟩
    · have m := (Finset.mem_Icc.mp hc).2
      exact Finset.mem_image.mpr ⟨x,h,by simp [f,min_eq_right m,max_eq_left m]⟩
  have cap := (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq (ground_card N))
  have part := Finset.card_sdiff_add_card_eq_card (straddled_subset_rooted F c)
  omega

private theorem sparse_cut {N : ℕ} {F : Finset (Finset ℤ)} {c a k : ℤ} {P : Finset ℤ}
    (hN : 6 ≤ N) {e : ℝ} (cap : (fee (Ground N) c : ℝ) ≤ e*N) (hcN : c ∈ Ground N)
    (hF : Legal (Ground N) F) (hP : P ∈ F) (hcP : c ∉ P)
    (hc : ∀ S ∈ F, ¬IsAP S → c ∈ S) (hk : 3 ≤ k) (hAP : APAt k a P) :
    ((PrivatePairExistence.CrookedMembers F).card : ℝ)+(RootedIntervals F c).card ≤
      5*(N : ℝ)^2/18+(e+4)*N := by
  obtain ⟨u, v, hE, hj⟩ := avoider_budget c P hF hP hcP hc
  have hr : ((PrivatePairExistence.CrookedMembers F).card : ℝ)+(StraddledIntervals F c).card ≤
      (IntervalPool (Ground N) c u v P).card+(fee (Ground N) c : ℝ) := by
    exact_mod_cast hj
  obtain ⟨hu, huc, hcv, hv⟩ := actual_supported_envelope_ground hcN hF hE
  obtain ⟨_hk, lo, hi, hm⟩ := hAP
  have hp := actual_interval_pool_sparse_residue (by omega : 6 ≤ N) hcN (hF.1 P hP)
    hcP hu huc hcv hv hk (fun x hx => ((hm x).mp hx).2.2)
  have hb : ((RootedIntervals F c).card : ℝ) ≤ (StraddledIntervals F c).card+N := by
    exact_mod_cast at_end hF c
  nlinarith only [hr, hp, hb, cap]

private theorem improved_step {N : ℕ} {F : Finset (Finset ℤ)}
    {P : Finset ℤ} {c a k : ℤ} (hN : 6 ≤ N) {e : ℝ} (cap : (fee (Ground N) c : ℝ) ≤ e*N) (hcN : c∈Ground N)
    (hF : Legal (Ground N) F) (hc : ∀ S∈F,¬IsAP S→c∈S)
    (hcross : ∀ S∈F,c∉S→(∃ x∈S,x<c) ∧ ∃ y∈S,c<y)
    (hP : P∈F) (hcP : c∉P) (hk : 3≤k) (hAP : APAt k a P) :
    (F.card:ℝ)≤(5/18+129/800)*(N:ℝ)^2+(N:ℝ)*HarmonicAbel29.Harmonic N+(e+3)*N := by
  have hroot : ∀ S∈F,IsInterval S→c∈S := by
    intro S hS hI
    by_contra hn
    exact hn (actual_interval_straddled_root hI (hcross S hS hn))
  have hp : ((PrivatePairExistence.CrookedMembers F).card:ℝ)+
      (RootedIntervals46.RootedIntervals F c).card+
      (F.filter (fun S=>IsAP S ∧ ¬IsInterval S)).card=F.card := by
    exact_mod_cast actual_family_three_part hroot
  have hCE := sparse_cut hN cap hcN hF hP hcP hc hk hAP
  let A := F.filter (fun S => IsAP S ∧ ¬IsInterval S)
  have sub : A⊆F := Finset.filter_subset _ _
  have law : Legal (Ground N) A := ⟨fun S hs => hF.1 S (sub hs),
    fun S hs T ht => hF.2 S (sub hs) T (sub ht)⟩
  have data (S) (hs : S∈A) : IsAP S ∧ ¬IsInterval S := (Finset.mem_filter.mp hs).2
  have hA := APTail208.actual_large_step_count (by omega) law
    (fun S hs => (data S hs).1)
    (fun S hs => actual_noninterval_card_two (data S hs).1 (data S hs).2)
    (fun S hs => actual_noninterval_step_two (data S hs).1 (data S hs).2)
  dsimp only [A] at hA
  nlinarith only [hp,hCE,hA]

open SimplexMoment57 EndpointEval131 PairHyperbolaExact131 PrefixSuper127

private theorem exactD (n : ℕ) : d3Eval n = DivCount 3 n := by
  have h := actual_pair_hyperbola_exact_sqrt n
  unfold PairHyperbola131.Z PairHyperbola131.T at h
  unfold d3Eval
  rw [d1Eval_sound,zEval_eq]
  omega

/- Remove the overlaps for the primes 2 and 3 in the middle two
coordinates of the quadruple sum. -/
private theorem moment {N k : ℕ} {c : ℤ} (hi : N-1≤k) (hc : c∈Ground N) (u : ℕ)
    (test : d3Eval k+d3Eval (k/36)≤u+d3Eval (k/4)+d3Eval (k/9)) :
    2*fee (Ground N) c≤u+4*N := by
  rw [exactD,exactD,exactD,exactD] at test
  have h := (mem_ground N c).mp hc
  have sub : Finset.Icc 1 (c.toNat-1+(N-c.toNat)) ⊆ Finset.Icc 1 k :=
    Finset.Icc_subset_Icc (by omega) (by omega)
  have main : (∑ d∈Ground N,((Distance c d).divisors.card)^2) ≤
      ∑ i∈Finset.Icc 1 k,i.divisors.card^2 := by
    have split := TwoSidedMoment62.actual_distance_sum_split hc
      (fun d => (d.divisors.card:ℝ)^2) (by simp)
    have eqn : (∑ d∈Ground N,((Distance c d).divisors.card)^2) =
        (∑ i∈Finset.Icc 1 (c.toNat-1),i.divisors.card^2) +
          ∑ i∈Finset.Icc 1 (N-c.toNat),i.divisors.card^2 := by exact_mod_cast split
    exact eqn.le.trans ((actual_second_moment_superadditive _ _).trans (Finset.sum_le_sum_of_subset sub))
  have saving := Finset.sum_le_sum (s := Ground N) (fun d _ => DescentWitness.price (Distance c d))
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_const,ground_card,smul_eq_mul,Nat.mul_comm N] at saving
  have := CompletePool126.actual_divisor_second_moment_full_two_three_nat k
  unfold fee
  omega

theorem moment_cap {N : ℕ} {c : ℤ} (hn : 950≤N) (hi : N<1000)
    (hc : c∈Ground N) : (fee (Ground N) c:ℝ)≤(1219/20000*N-363/20)*N := by
  have m : 20000*fee (Ground N) c+363000*N≤1219*N*N := by
    have sq {t : ℕ} (l : t≤N) (a : 403000≤1219*t) :
        1219*t*t+403000*N≤1219*N*N+403000*t := by
      nlinarith only [Nat.mul_le_mul_right (N-t) a,Nat.mul_le_mul_left N l,
        Nat.mul_le_mul_left t l,Nat.sub_add_cancel l,
        congrArg (fun u => 1219*t*u) (Nat.sub_add_cancel l)]
    by_cases small : N≤960
    · have h := moment (by omega : N-1≤959) hc 71729 (by decide +kernel)
      have := sq hn (by decide)
      omega
    by_cases mid : N≤978
    · have h := moment (by omega : N-1≤977) hc 73848 (by decide +kernel)
      have := sq (show 961≤N by omega) (by decide)
      omega
    have h := moment (by omega : N-1≤998) hc 77380 (by decide +kernel)
    have := sq (show 979≤N by omega) (by decide)
    omega
  have h : 20000*(fee (Ground N) c:ℝ)+363000*N≤1219*N*N := by exact_mod_cast m
  nlinarith only [h]

theorem orient {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 950≤N) (hi : N<1000) (hc : c∈Ground N) (law : Legal (Ground N) F)
    (root : ∀ S∈F, ¬IsAP S → c∈S) (near : (N:ℝ)^2/2-763/100*N ≤ F.card) :
    Rooted F c ∨ ∃P∈F,c∉P ∧ ((∀x∈P,x<c) ∨ ∀x∈P,c<x) := by
  by_cases all : Rooted F c
  · exact .inl all
  apply Or.inr
  by_contra none
  have cross := actual_no_one_sided_cross none
  have out : ∃P∈F,c∉P := by
    change ¬∀P∈F,c∈P at all
    push Not at all
    exact all
  have cap := moment_cap lo hi hc
  have n : (950:ℝ)≤N := by exact_mod_cast lo
  have nn := mul_le_mul_of_nonneg_right n (Nat.cast_nonneg (α:=ℝ) N)
  by_cases large : LargeStepAvoider F c
  · obtain ⟨P,hp,miss,d,hd,a,ap⟩ := large
    have cut := improved_step (by omega : 6≤N) cap hc law root cross hp miss (by exact_mod_cast hd) ap
    have harm : Harmonic N≤751/100 := by
      have h := RootHeight20258.harmonic_tangent N 1024 (by decide)
      norm_num only [Nat.reduceSub,Nat.cast_ofNat] at h
      linarith only [h,Dual1310Harmonic.tangent,show (N:ℝ)≤999 by exact_mod_cast (show N≤999 by omega)]
    nlinarith only [near,cut,nn,n,mul_le_mul_of_nonneg_left harm (Nat.cast_nonneg (α:=ℝ) N)]
  · have cut := two_step (by omega : 6≤N) cap hc law root cross large out
    nlinarith only [near,cut,nn,n]

theorem actual_initial_preparation {N : ℕ} {F : Finset (Finset ℤ)}
    (hN : 950≤N) (hhigh : N<1000)
    (hF : Legal (Ground N) F) (hcard : B N≤F.card)
    (hcommon : ∃c∈Ground N,∀S∈Retained N 12 F,¬IsAP S→c∈S) :
    F.card≤B N ∨ ∃H : Finset (Finset ℤ),∃c L R : ℕ,∃P T : Finset ℤ,
      (H=F ∨ H=Family N F) ∧ H.card=F.card ∧ RootModel291012.Start N c L R H P T := by
  obtain ⟨c,hc,hroot⟩ := hcommon
  -- Restoring all rooted members costs no new avoider in the orientation argument.
  let G := GenericRecovery291012.Readded N 12 F c
  have sub : G⊆F := Finset.sdiff_subset
  have law : Legal (Ground N) G :=
    ⟨fun S hs => hF.1 S (sub hs),fun S hs T ht => hF.2 S (sub hs) T (sub ht)⟩
  have near : (N:ℝ)^2/2-763/100*N≤G.card := by
    have om := MarginAvoiders.actual_omitted hN (by omega) hc hF hcard hroot
    have lower := RawEndpoint113.original_quarter_card_lower (by omega : 1≤N) hcard
    have cost : (F.card:ℝ)≤(G.card:ℝ)+738/100*N := by
      have drop : (TerminalDeficit51.OmittedAvoiders N 12 F c)⊆F :=
        (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
      have eq : G.card+(TerminalDeficit51.OmittedAvoiders N 12 F c).card=F.card :=
        Finset.card_sdiff_add_card_eq_card drop
      have h : 100*(F.card:ℝ)≤100*(G.card:ℝ)+738*N := by
        exact_mod_cast (show 100*F.card≤100*G.card+738*N by omega)
      linarith only [h]
    linarith only [lower,cost]
  have hcase : Rooted (Retained N 12 F) c ∨ ∃P∈Retained N 12 F,c∉P ∧
      ((∀x∈P,x<c) ∨ ∀x∈P,c<x) := by
    rcases orient hN hhigh hc law (GenericRecovery291012.actual_readded_root hroot) near with all|⟨P,hP,miss,out⟩
    · exact .inl (fun S hs => all S (GenericRecovery291012.actual_retained_subset_readded N 12 F c hs))
    · have hit : P∈Avoiders G c := Finset.mem_filter.mpr ⟨hP,miss⟩
      rw [show Avoiders G c=Avoiders (Retained N 12 F) c from
        TerminalDeficit51.actual_avoider_readdition N 12 F c] at hit
      exact .inr ⟨P,(Finset.mem_filter.mp hit).1,miss,out⟩
  obtain ⟨H,hHF,hLH,hcardH,_hD,_hG,d,hd,hrootH,hcaseH⟩ :=
    actual_retained_right_orientation N 12 F c hF hc hroot hcase
  have hnearH : B N≤H.card := by omega
  rcases hcaseH with hstar | hright
  · have hb := MarginStar.actual_upper hN (by omega)
      hd hLH hstar
    exact Or.inl (by omega)
  · by_cases htwo : 2≤(Retained N 12 H).card
    swap
    · obtain ⟨Q,hqa,_⟩ := hright
      have hq := (Finset.mem_filter.mp hqa).1
      have mem : Q∈H := (Finset.mem_sdiff.mp hq).1
      have many : 1<H.card := by unfold B at hnearH; omega
      obtain ⟨S,hs,ne⟩ := Finset.exists_mem_ne many Q
      obtain ⟨x,hx⟩ := isAP_nonempty (hLH.2 S hs Q mem ne)
      have xq := (Finset.mem_inter.mp hx).2
      exact Or.inl (by
        have paid := MarginStar.actual_upper hN (by omega) (hLH.1 Q mem xq) hLH (by
          intro Y hy
          have := Finset.card_le_one.mp (by omega : (Retained N 12 H).card≤1) Y hy Q hq
          exact this.symm ▸ xq)
        omega)
    obtain ⟨L,R,hLc,hLR,hRN,hP,hT,henv⟩ := actual_outside_member_envelope
      (actual_retained_legal hLH) htwo hright
    have hddata := (mem_ground N d).mp hd
    let c' := d.toNat
    have hcast : (c' : ℤ)=d := by dsimp only [c'];omega
    have hc' : (c' : ℤ)∈Ground N := by rwa [hcast]
    have hcL : c'<L := by omega
    have hroot' : ∀S∈Retained N 12 H,¬IsAP S→(c' : ℤ)∈S := by
      simpa only [hcast] using hrootH
    obtain ⟨P,hPG,hLP⟩ := hP
    obtain ⟨T,hTG,hTR⟩ := hT
    have hPF := (Finset.mem_filter.mp hPG).1
    have hcP : (c' : ℤ)∉P := by simpa only [hcast] using (Finset.mem_filter.mp hPG).2
    have hTF := (Finset.mem_filter.mp hTG).1
    have hcT : (c' : ℤ)∉T := by simpa only [hcast] using (Finset.mem_filter.mp hTG).2
    have houtside : ∀S∈Retained N 12 H,(c' : ℤ)∉S→
        (∃u∈S,u≤(L : ℤ)) ∧ ∃v∈S,(R : ℤ)≤v := by
      intro S hS hcS
      have hSG : S∈Avoiders (Retained N 12 H) d :=
        Finset.mem_filter.mpr ⟨hS,by simpa only [←hcast] using hcS⟩
      obtain ⟨⟨a,ha,haL,_haMin⟩,b,hb,hRb,_hbMax⟩ := henv S hSG
      exact ⟨⟨a,ha,haL⟩,b,hb,hRb⟩
    exact Or.inr ⟨H,c',L,R,P,T,hHF,hcardH,
      ⟨hc',hLH,hnearH,hcL,hLR,hRN,hroot',hPF,hcP,hLP,hTF,hcT,hTR,houtside⟩⟩

#print axioms actual_initial_preparation
end
end JSP233.MarginStart
