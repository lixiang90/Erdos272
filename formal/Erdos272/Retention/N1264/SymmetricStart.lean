module

public import Erdos272.Retention.N1264.SymmetricStar
public import Erdos272.Arithmetic.N1310.Dual1310Harmonic
public import Erdos272.Counting.N2100.ExclusiveWitness
public import Erdos272.Arithmetic.CompletePool126
public import Erdos272.Arithmetic.EndpointEval131
public import Erdos272.Arithmetic.PairHyperbolaExact131
public import Erdos272.Arithmetic.PrefixSuper127

@[expose] public section
namespace JSP233.SymmetricStart
open StarCompletion APGeometry DenseDeletion40 HarmonicAbel29
open FamilyReflect43 OutsideEnvelope43 Reflect37 WitnessInterval43 CrossGap20258
open InitialPreparation109474 HarmonicLog55 RestrictedWitness44
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open ExclusiveWitness Straddling47 OneSided47 NonIntervalAP47

private theorem improved_step {N : ℕ} {F : Finset (Finset ℤ)}
    {P : Finset ℤ} {c a k : ℤ} (hN : 6 ≤ N) {e : ℝ} (cap : (fee (Ground N) c : ℝ) ≤ e*N) (hcN : c∈Ground N)
    (hF : Legal (Ground N) F) (hc : ∀ S∈F,¬IsAP S→c∈S)
    (hcross : ∀ S∈F,c∉S→(∃ x∈S,x<c) ∧ ∃ y∈S,c<y)
    (hP : P∈F) (hcP : c∉P) (hk : 3≤k) (hAP : APAt k a P) :
    (F.card:ℝ)≤(5/18+129/800)*(N:ℝ)^2+(N:ℝ)*HarmonicAbel29.Harmonic N+(e+4)*N := by
  have hroot : ∀ S∈F,IsInterval S→c∈S := by
    intro S hS hI
    by_contra hn
    exact hn (actual_interval_straddled_root hI (hcross S hS hn))
  have hp : ((PrivatePairExistence.CrookedMembers F).card:ℝ)+
      (RootedIntervals46.RootedIntervals F c).card+
      (F.filter (fun S=>IsAP S ∧ ¬IsInterval S)).card=F.card := by
    exact_mod_cast actual_family_three_part hroot
  have hCE := sparse_rooted hN cap hcN hF hP hcP hc hk hAP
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
private theorem moment {N k : ℕ} {c : ℤ} (hi : N≤k) (hc : c∈Ground N) (u : ℕ)
    (test : d3Eval k+d3Eval (k/36)+4*d1Eval k≤u+d3Eval (k/4)+d3Eval (k/9)) :
    2*(fee (Ground N) c:ℝ)≤u := by
  rw [exactD,exactD,exactD,exactD,d1Eval_sound,←first_moment_eq] at test
  have ev : (DivCount 3 k:ℝ)+(DivCount 3 (k/36):ℝ)+4*(∑ i∈Finset.Icc 1 k,(i.divisors.card:ℝ))≤
      u+(DivCount 3 (k/4):ℝ)+(DivCount 3 (k/9):ℝ) := by exact_mod_cast test
  have exc := (actual_exception_whole_prefix hc).trans (prefix_exception_monotone hi)
  unfold TwoSidedMoment62.PrefixException at exc
  let q := ∑ d∈Ground N,((Distance c d).divisors.card)^2
  let v := ∑ d∈Ground N,(Distance c d).divisors.card
  have half : 2*(fee (Ground N) c:ℝ)≤WitnessException (Ground N) c+2*(v:ℝ) := by
    exact_mod_cast (show 2*(q/2+2*v)≤q+2*v+2*v by omega)
  have first : (v:ℝ) ≤ ∑ i∈Finset.Icc 1 k,(i.divisors.card:ℝ) := by
    have h := (mem_ground N c).mp hc
    have sub : Finset.Icc 1 (c.toNat-1+(N-c.toNat)) ⊆ Finset.Icc 1 k :=
      Finset.Icc_subset_Icc (by omega) (by omega)
    dsimp only [v]
    rw [Nat.cast_sum,TwoSidedMoment62.actual_distance_sum_split hc
      (fun d => (d.divisors.card:ℝ)) (by simp)]
    exact_mod_cast (actual_first_moment_superadditive (c.toNat-1) (N-c.toNat)).trans
      (Finset.sum_le_sum_of_subset sub)
  linarith only [exc,half,first,ev,CompletePool126.actual_divisor_second_moment_full_two_three k]

theorem moment_cap {N : ℕ} {c : ℤ} (hn : 1264≤N) (hi : N<1310)
    (hc : c∈Ground N) : (fee (Ground N) c:ℝ)≤(3/50*N-383/20)*N := by
  have t (b : ℕ) (h : b≤N) : (b:ℝ)≤N := by exact_mod_cast h
  by_cases a : N≤1276
  · have n := t 1264 hn
    have m := moment a hc 143152 (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at n m
    linarith only [m,n,sq_nonneg ((N:ℝ)-1264)]
  by_cases b : N≤1289
  · have n := t 1277 (by omega)
    have m := moment b hc 144684 (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at n m
    linarith only [m,n,sq_nonneg ((N:ℝ)-1277)]
  have n := t 1290 (by omega)
  have m := moment (by omega : N≤1309) hc 147629 (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at n m
  linarith only [m,n,sq_nonneg ((N:ℝ)-1290)]

theorem orient {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 1264≤N) (hi : N<1310) (hc : c∈Ground N) (law : Legal (Ground N) F)
    (root : ∀ S∈F, ¬IsAP S → c∈S) (near : (N:ℝ)^2/2-17/2*N ≤ F.card) :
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
  have n : (1264:ℝ)≤N := by exact_mod_cast lo
  have nn := mul_le_mul_of_nonneg_right n (Nat.cast_nonneg (α:=ℝ) N)
  by_cases large : LargeStepAvoider F c
  · obtain ⟨P,hp,miss,d,hd,a,ap⟩ := large
    have cut := improved_step (by omega : 6≤N) cap hc law root cross hp miss (by exact_mod_cast hd) ap
    have harm : Harmonic N≤779/100 := by
      have h := RootHeight20258.harmonic_tangent N 1024 (by decide)
      norm_num only [Nat.reduceSub,Nat.cast_ofNat] at h
      linarith only [h,Dual1310Harmonic.tangent,show (N:ℝ)≤1309 by exact_mod_cast (show N≤1309 by omega)]
    nlinarith only [near,cut,nn,n,mul_le_mul_of_nonneg_left harm (Nat.cast_nonneg (α:=ℝ) N)]
  · have cut := two_step (by omega : 6≤N) cap hc law root cross large out
    nlinarith only [near,cut,nn,n]

theorem actual_initial_preparation {N : ℕ} {F : Finset (Finset ℤ)}
    (hN : 1264≤N) (hhigh : N<1310)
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
  have near : (N:ℝ)^2/2-17/2*N≤G.card := by
    have om := SymmetricAvoiders.actual_omitted hN (by omega) hc hF hcard hroot
    have lower : 2*(N.choose 2:ℝ)≤2*(G.card:ℝ)+16*N := by
      have drop : (TerminalDeficit51.OmittedAvoiders N 12 F c)⊆F :=
        (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
      have eq : G.card+(TerminalDeficit51.OmittedAvoiders N 12 F c).card=F.card :=
        Finset.card_sdiff_add_card_eq_card drop
      exact_mod_cast (show 2*N.choose 2≤2*G.card+16*N by unfold B at hcard; omega)
    rw [Nat.cast_choose_two] at lower
    nlinarith only [lower,Nat.cast_nonneg (α:=ℝ) N]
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
  · have hb := SymmetricStar.actual_upper hN (by omega)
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
        have paid := SymmetricStar.actual_upper hN (by omega) (hLH.1 Q mem xq) hLH (by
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
end JSP233.SymmetricStart
