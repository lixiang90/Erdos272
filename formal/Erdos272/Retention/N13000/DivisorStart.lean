module

public import Erdos272.Retention.N13000.DivisorStar

@[expose] public section
namespace JSP233.DivisorStart
open StarCompletion APGeometry DenseDeletion40 HarmonicAbel29
open FamilyReflect43 OutsideEnvelope43 Reflect37 WitnessInterval43 CrossGap20258
open InitialPreparation109474 HarmonicLog55 RestrictedWitness44
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem smaller_cap {N : ℕ} {c : ℤ} (hn : 1 ≤ N) (hi : N < 13906)
    (hc : c ∈ Ground N) : (WitnessException (Ground N) c : ℝ) ≤ 342*N := by
  have one : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have top : (N:ℝ)≤13906 := by exact_mod_cast hi.le
  have up : (N:ℝ)≤(2:ℝ)^13*(131/100)^2 := top.trans (by norm_num)
  have log := Real.log_le_log (by linarith only [one] : (0:ℝ)<N) up
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at log
  have two : Real.log 2 ≤ 347/500 := Real.log_two_lt_d9.le.trans (by norm_num)
  have step := Real.log_le_sub_one_of_pos (show (0:ℝ)<131/100 by norm_num)
  have ell : Real.log N ≤ 483/50 := by norm_num at log; linarith only [log,two,step]
  have hh : Harmonic N ≤ 1033/100 :=
    (HarmonicSharp39.actual_harmonic_tight N 14 (by omega)).trans (by norm_num)
  have hl := Real.log_nonneg one
  have poly : SimplexPolynomial (Real.log N) (Harmonic N) ≤ SimplexPolynomial (483/50) (1033/100) := by
    dsimp only [SimplexPolynomial]
    gcongr
  have sc := mul_le_mul_of_nonneg_left poly (Nat.cast_nonneg (α := ℝ) N)
  norm_num [SimplexPolynomial] at sc
  have realBudget := TwoSidedMoment62.actual_simplex_exception_half hc
  dsimp only [SimplexPolynomial] at realBudget
  nlinarith only [sc,realBudget,one]

theorem retained {N : ℕ} {F : Finset (Finset ℤ)}
    (lo : 13000≤N) (hi : N<13906) (law : Legal (Ground N) F) (near : B N≤F.card) :
    17*(N:ℝ)^2/36 < (Retained N 12 F).card ∧ 2≤(Retained N 12 F).card := by
  have cost := FringeStart.deletion (by omega) (by omega) law
  have eqn : ((Retained N 12 F).card:ℝ)+(Deleted N 12 F).card=F.card := by
    exact_mod_cast actual_deletion_card_identity N 12 F
  have lower : (N.choose 2:ℝ)+1≤F.card := by
    exact_mod_cast (show N.choose 2+1≤F.card by unfold B at near; omega)
  rw [Nat.cast_choose_two] at lower
  have h : (13000:ℝ)≤N := by exact_mod_cast lo
  have prod := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) N)
  constructor
  · nlinarith only [cost,eqn,lower,h,prod]
  · exact_mod_cast (show (2:ℝ)≤(Retained N 12 F).card by nlinarith only [cost,eqn,lower,h,prod])

theorem actual_initial_preparation {N : ℕ} {F : Finset (Finset ℤ)}
    (hN : 13000≤N) (hhigh : N<13906)
    (hF : Legal (Ground N) F) (hcard : B N≤F.card)
    (hcommon : ∃c∈Ground N,∀S∈Retained N 12 F,¬IsAP S→c∈S) :
    F.card≤B N ∨ ∃H : Finset (Finset ℤ),∃c L R : ℕ,∃P T : Finset ℤ,
      (H=F ∨ H=Family N F) ∧ H.card=F.card ∧ RootModel291012.Start N c L R H P T := by
  obtain ⟨c,hc,hroot⟩ := hcommon
  have hG := actual_retained_legal (r := 12) hF
  have hcase := CrossRootGap.actual_near_one_sided_reduction (e := 342) (by omega : 6 ≤ N)
    (smaller_cap (by omega) hhigh hc)
    ((HarmonicSharp39.actual_harmonic_tight N 14 (by omega)).trans (by norm_num))
    (by exact_mod_cast (show 36*(342+18) ≤ N by omega))
    (by exact_mod_cast (show 144*(342+4) ≤ 5*N by omega)) hc hG hroot
    (retained hN hhigh hF hcard).1
  obtain ⟨H,hHF,hLH,hcardH,_hD,_hG,d,hd,hrootH,hcaseH⟩ :=
    actual_retained_right_orientation N 12 F c hF hc hroot hcase
  have hnearH : B N≤H.card := by omega
  rcases hcaseH with hstar | hright
  · have hb := DivisorRetainedStar.actual_upper hN (by omega)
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
end JSP233.DivisorStart
