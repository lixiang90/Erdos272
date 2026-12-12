module

public import Erdos272.Retention.N3400.CoverStar
public import Erdos272.Arithmetic.DivisorMoment122
public import Erdos272.Arithmetic.PrefixSuper127

@[expose] public section
namespace JSP233.CoverStart
open StarCompletion APGeometry DenseDeletion40 HarmonicAbel29
open FamilyReflect43 OutsideEnvelope43 Reflect37 WitnessInterval43 CrossGap20258
open InitialPreparation109474 HarmonicLog55 RestrictedWitness44
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open CrossRootGap Straddling47 OneSided47 NonIntervalAP47

private theorem improved_step {N : ℕ} {F : Finset (Finset ℤ)}
    {P : Finset ℤ} {c a k : ℤ} (hN : 6 ≤ N) {e : ℝ} (cap : (WitnessException (Ground N) c : ℝ) ≤ e*N) (hcN : c∈Ground N)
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

open IntrinsicTriples208 DivisorMoment122

theorem deletion {N : ℕ} {F : Finset (Finset ℤ)}
    (lo : 3400≤N) (hi : N≤2^18) (law : Legal (Ground N) F) :
    ((Deleted N 12 F).card:ℝ) ≤ 120*N := by
  let A := Deleted N 12 F
  have sub : A⊆F := actual_deleted_subset N 12 F
  have cap := actual_capacity law
  rw [ground_card] at cap
  have bound : (∑ S∈F,((Pool S).card:ℝ))≤N.choose 3 := by exact_mod_cast cap
  have mass : (A.card:ℝ)*((N:ℝ)^2/720)≤(N.choose 3:ℝ) := calc
    _ = ∑ _S∈A,(N:ℝ)^2/720 := by simp
    _ ≤ ∑ S∈A,((Pool S).card:ℝ) := by
      apply Finset.sum_le_sum
      intro S hs
      obtain ⟨mem,bad,size⟩ := Finset.mem_filter.mp hs
      have sq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) N)
        (show (N:ℝ)≤12*S.card by exact_mod_cast size.le) 2
      have big : 284≤S.card := by omega
      by_cases wide : 295≤S.card
      · apply le_trans _ (CoverAvoiders.pool hi (law.1 S mem) bad wide)
        nlinarith only [sq,sq_nonneg (N:ℝ)]
      have p := LargeOmitter20258.pool_at_266 hi (law.1 S mem) bad (by omega)
      have pr : (17500:ℝ)≤(Pool S).card := by exact_mod_cast p
      have small : (N:ℝ)≤3527 := by exact_mod_cast (show N≤3527 by omega)
      nlinarith only [pr,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) N),small]
    _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)).trans bound
  rw [APResidual208.cast_choose_three] at mass
  have pos : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  change (A.card:ℝ) ≤ 120*N
  apply le_of_mul_le_mul_right _ (show 0<(N:ℝ)^2 by positivity)
  nlinarith only [mass,mul_le_mul_of_nonneg_right pos (Nat.cast_nonneg (α:=ℝ) N),pos]

private theorem affine {n L : ℝ} (lo : 3400≤n) (hi : n≤4000)
    (h : L≤815/100+(n-3400)/4096) (hl : 0≤L) :
    Q3 L+18≤185+(n-3400)/50 := by
  have step := q3_monotone hl h
  let t := (n-3400)/4096
  have a : 0≤t := by unfold t; linarith only [lo]
  have b : t≤1 := by unfold t; linarith only [hi]
  have h2 := mul_le_mul_of_nonneg_right b a
  have h3 := mul_le_mul_of_nonneg_right b (sq_nonneg t)
  change Q3 L≤Q3 (815/100+t) at step
  have eq : n=3400+4096*t := by unfold t; ring
  unfold Q3 at step ⊢
  nlinarith only [step,eq,a,h2,h3]

theorem moment_cap {N : ℕ} {c : ℤ} (hn : 3400 ≤ N) (hi : N < 4000)
    (hc : c∈Ground N) : (WitnessException (Ground N) c : ℝ) ≤ (185+((N:ℝ)-3400)/50)*N := by
  have n : (3400 : ℝ) ≤ N := by exact_mod_cast hn
  have one : (1 : ℝ) ≤ N := by linarith only [n]
  have up := Real.log_le_sub_one_of_pos (show 0<(N:ℝ)/2^12 by positivity)
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow] at up
  have two : Real.log 2 ≤ 69315/100000 := Real.log_two_lt_d9.le.trans (by norm_num)
  have ell : Real.log N ≤ 815/100+((N:ℝ)-3400)/4096 := by norm_num at up; linarith only [up,two]
  have hh : Harmonic N ≤ 9 :=
    (HarmonicSharp39.actual_harmonic_tight N 12 (by omega)).trans (by norm_num)
  have hl := Real.log_nonneg one
  have m := actual_divisor_second_moment_prefix (by omega : 1≤N)
  have first := SimplexMoment57.actual_divisor_first_moment N
  have q := mul_le_mul_of_nonneg_left (affine n (by exact_mod_cast hi.le) ell hl) (Nat.cast_nonneg (α:=ℝ) N)
  have h := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) N)
  have e := PrefixSuper127.actual_exception_whole_prefix hc
  dsimp only [TwoSidedMoment62.PrefixException] at e
  linarith only [m,first,q,h,e,one]

theorem retained {N : ℕ} {F : Finset (Finset ℤ)}
    (lo : 3400≤N) (hi : N<4000) (law : Legal (Ground N) F) (near : B N≤F.card) :
    (N:ℝ)^2/2-121*N ≤ (Retained N 12 F).card ∧ 2≤(Retained N 12 F).card := by
  have cost := deletion (by omega) (by omega) law
  have eqn : ((Retained N 12 F).card:ℝ)+(Deleted N 12 F).card=F.card := by
    exact_mod_cast actual_deletion_card_identity N 12 F
  have lower : (N.choose 2:ℝ)+1≤F.card := by
    exact_mod_cast (show N.choose 2+1≤F.card by unfold B at near; omega)
  rw [Nat.cast_choose_two] at lower
  have h : (3400:ℝ)≤N := by exact_mod_cast lo
  have prod := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) N)
  constructor
  · nlinarith only [cost,eqn,lower,h,prod]
  · exact_mod_cast (show (2:ℝ)≤(Retained N 12 F).card by nlinarith only [cost,eqn,lower,h,prod])

theorem orient {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 3400≤N) (hi : N<4000) (hc : c∈Ground N) (law : Legal (Ground N) F)
    (root : ∀ S∈F, ¬IsAP S → c∈S) (near : (N:ℝ)^2/2-9*N ≤ F.card) :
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
  have cap := moment_cap (by omega) (by omega) hc
  have n : (3400:ℝ)≤N := by exact_mod_cast lo
  have nn := mul_le_mul_of_nonneg_right n (Nat.cast_nonneg (α:=ℝ) N)
  by_cases large : LargeStepAvoider F c
  · obtain ⟨P,hp,miss,d,hd,a,ap⟩ := large
    have cut := improved_step (by omega : 6≤N) cap hc law root cross hp miss (by exact_mod_cast hd) ap
    have harm : Harmonic N≤9 :=
      (HarmonicSharp39.actual_harmonic_tight N 12 (by omega)).trans (by norm_num)
    nlinarith only [near,cut,nn,n,mul_le_mul_of_nonneg_left harm (Nat.cast_nonneg (α:=ℝ) N)]
  · have cut := two_step (by omega : 6≤N) cap hc law root cross large out
    nlinarith only [near,cut,nn,n]

theorem actual_initial_preparation {N : ℕ} {F : Finset (Finset ℤ)}
    (hN : 3400≤N) (hhigh : N<4000)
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
  have near : (N:ℝ)^2/2-9*N≤G.card := by
    have om := CoverAvoiders.actual_omitted hN (by omega) hc hF hcard hroot
    have lower : (N.choose 2:ℝ)≤(G.card:ℝ)+8*N := by
      have drop : (TerminalDeficit51.OmittedAvoiders N 12 F c)⊆F :=
        (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
      have eq : G.card+(TerminalDeficit51.OmittedAvoiders N 12 F c).card=F.card :=
        Finset.card_sdiff_add_card_eq_card drop
      exact_mod_cast (show N.choose 2≤G.card+8*N by unfold B at hcard; omega)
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
  · have hb := CoverStar.actual_upper hN (by omega)
      hd hLH hstar
    exact Or.inl (by omega)
  · have htwo := (retained hN hhigh hLH hnearH).2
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
end JSP233.CoverStart
