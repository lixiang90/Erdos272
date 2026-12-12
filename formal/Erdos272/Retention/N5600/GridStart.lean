module

public import Erdos272.Retention.N5600.GridStar

@[expose] public section
namespace JSP233.GridStart
open StarCompletion APGeometry DenseDeletion40 HarmonicAbel29
open FamilyReflect43 OutsideEnvelope43 Reflect37 WitnessInterval43 CrossGap20258
open InitialPreparation109474 HarmonicLog55 RestrictedWitness44
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open CrossRootGap Straddling47 OneSided47

theorem smaller_cap {N : ℕ} {c : ℤ} (hn : 1 ≤ N) (hi : N < 6000)
    (hc : c ∈ Ground N) : (WitnessException (Ground N) c : ℝ) ≤ 277*N := by
  have one : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have up : (N:ℝ)≤(2:ℝ)^12*(122/100)^2 :=
    (show (N:ℝ)≤6000 by exact_mod_cast hi.le).trans (by norm_num)
  have log := Real.log_le_log (by linarith only [one] : (0:ℝ)<N) up
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at log
  have piece := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<122/100)
  have two : Real.log 2 ≤ 347/500 := Real.log_two_lt_d9.le.trans (by norm_num)
  have ell : Real.log N ≤ 877/100 := by norm_num at log; linarith only [log,two,piece]
  have hh : Harmonic N ≤ 97/10 :=
    (HarmonicSharp39.actual_harmonic_tight N 13 (by omega)).trans (by norm_num)
  have hl := Real.log_nonneg one
  have poly : SimplexPolynomial (Real.log N) (Harmonic N) ≤ SimplexPolynomial (877/100) (97/10) := by
    dsimp only [SimplexPolynomial]
    gcongr
  have sc := mul_le_mul_of_nonneg_left poly (Nat.cast_nonneg (α := ℝ) N)
  norm_num [SimplexPolynomial] at sc
  have realBudget := TwoSidedMoment62.actual_simplex_exception_half hc
  dsimp only [SimplexPolynomial] at realBudget
  nlinarith only [sc,realBudget,one]

theorem retained {N : ℕ} {F : Finset (Finset ℤ)}
    (lo : 5600≤N) (hi : N<6000) (law : Legal (Ground N) F) (near : B N≤F.card) :
    (N:ℝ)^2/2-97*N ≤ (Retained N 12 F).card ∧ 2≤(Retained N 12 F).card := by
  have cost := FringeStart.deletion (by omega) (by omega) law
  have eqn : ((Retained N 12 F).card:ℝ)+(Deleted N 12 F).card=F.card := by
    exact_mod_cast actual_deletion_card_identity N 12 F
  have lower : (N.choose 2:ℝ)+1≤F.card := by
    exact_mod_cast (show N.choose 2+1≤F.card by unfold B at near; omega)
  rw [Nat.cast_choose_two] at lower
  have h : (5600:ℝ)≤N := by exact_mod_cast lo
  have prod := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) N)
  constructor
  · nlinarith only [cost,eqn,lower,h,prod]
  · exact_mod_cast (show (2:ℝ)≤(Retained N 12 F).card by nlinarith only [cost,eqn,lower,h,prod])

theorem orient {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 5600≤N) (hi : N<6000) (hc : c∈Ground N) (law : Legal (Ground N) F)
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
  have cap := smaller_cap (by omega) hi hc
  have n : (5600:ℝ)≤N := by exact_mod_cast lo
  have nn := mul_le_mul_of_nonneg_right n (Nat.cast_nonneg (α:=ℝ) N)
  by_cases large : LargeStepAvoider F c
  · obtain ⟨P,hp,miss,d,hd,a,ap⟩ := large
    have cut := large_step (by omega : 6≤N) cap hc law root cross hp miss (by exact_mod_cast hd) ap
    have harm : Harmonic N≤12 :=
      (HarmonicSharp39.actual_harmonic_tight N 14 (by omega)).trans (by norm_num)
    nlinarith only [near,cut,nn,n,mul_le_mul_of_nonneg_left harm (Nat.cast_nonneg (α:=ℝ) N)]
  · have cut := two_step (by omega : 6≤N) cap hc law root cross large out
    nlinarith only [near,cut,nn,n]

theorem actual_initial_preparation {N : ℕ} {F : Finset (Finset ℤ)}
    (hN : 5600≤N) (hhigh : N<6000)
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
    have om := GridAvoiders.actual_omitted hN (by omega) hc hF hcard hroot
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
  · have hb := GridStar.actual_upper hN (by omega)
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
end JSP233.GridStart
