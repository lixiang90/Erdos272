module

public import Erdos272.Retention.N13906.FringeStar

@[expose] public section
namespace JSP233.FringeStart
open StarCompletion APGeometry DenseDeletion40 HarmonicAbel29
open FamilyReflect43 OutsideEnvelope43 Reflect37 WitnessInterval43 CrossGap20258
open InitialPreparation109474 HarmonicLog55 RestrictedWitness44
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem smaller_cap {N : ℕ} {c : ℤ} (hn : 1 ≤ N) (hi : N < 2^14)
    (hc : c ∈ Ground N) : (WitnessException (Ground N) c : ℝ) ≤ 360*N := by
  have one : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have pow : (N : ℝ) ≤ (2 : ℝ)^14 := by exact_mod_cast hi.le
  have log := Real.log_le_log (by linarith only [one] : (0 : ℝ) < N) pow
  rw [Real.log_pow] at log
  have two : Real.log 2 ≤ 7/10 := Real.log_two_lt_d9.le.trans (by norm_num)
  have ell : Real.log N ≤ 49/5 := by norm_num at log; linarith only [log,two]
  have hh : Harmonic N ≤ 12 := (HarmonicSharp39.actual_harmonic_tight N 14 hi).trans (by norm_num)
  have hl := Real.log_nonneg one
  have poly : SimplexPolynomial (Real.log N) (Harmonic N) ≤ SimplexPolynomial (49/5) 12 := by
    dsimp only [SimplexPolynomial]
    gcongr
  have sc := mul_le_mul_of_nonneg_left poly (Nat.cast_nonneg (α := ℝ) N)
  norm_num [SimplexPolynomial] at sc
  have realBudget := TwoSidedMoment62.actual_simplex_exception_half hc
  dsimp only [SimplexPolynomial] at realBudget
  nlinarith only [sc,realBudget,one]

open IntrinsicTriples208

/-- Every deletion costs at least N²/576 private triples. -/
theorem deletion {N : ℕ} {F : Finset (Finset ℤ)}
    (lo : 4800≤N) (hi : N≤2^18) (law : Legal (Ground N) F) :
    ((Deleted N 12 F).card:ℝ) ≤ 96*N := by
  let A := Deleted N 12 F
  have sub : A⊆F := actual_deleted_subset N 12 F
  have cap := actual_capacity law
  rw [ground_card] at cap
  have bound : (∑ S∈F,((Pool S).card:ℝ))≤N.choose 3 := by exact_mod_cast cap
  have mass : (A.card:ℝ)*((N:ℝ)^2/576)≤(N.choose 3:ℝ) := calc
    _ = ∑ _S∈A,(N:ℝ)^2/576 := by simp
    _ ≤ ∑ S∈A,((Pool S).card:ℝ) := by
      apply Finset.sum_le_sum
      intro S hs
      obtain ⟨mem,bad,size⟩ := Finset.mem_filter.mp hs
      have sq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) N)
        (show (N:ℝ)≤12*S.card by exact_mod_cast size.le) 2
      apply le_trans _ (RootAvoiderCount20258.pool_quarter hi (law.1 S mem) bad (by omega))
      nlinarith only [sq]
    _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)).trans bound
  rw [APResidual208.cast_choose_three] at mass
  have pos : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  change (A.card:ℝ) ≤ 96*N
  apply le_of_mul_le_mul_right _ (show 0<(N:ℝ)^2 by positivity)
  nlinarith only [mass,mul_le_mul_of_nonneg_right pos (Nat.cast_nonneg (α:=ℝ) N),pos]

theorem retained {N : ℕ} {F : Finset (Finset ℤ)}
    (lo : 13906≤N) (hi : N<2^14) (law : Legal (Ground N) F) (near : B N≤F.card) :
    17*(N:ℝ)^2/36 < (Retained N 12 F).card ∧ 2≤(Retained N 12 F).card := by
  have cost := deletion (by omega) (by omega) law
  have eqn : ((Retained N 12 F).card:ℝ)+(Deleted N 12 F).card=F.card := by
    exact_mod_cast actual_deletion_card_identity N 12 F
  have lower : (N.choose 2:ℝ)+1≤F.card := by
    exact_mod_cast (show N.choose 2+1≤F.card by unfold B at near; omega)
  rw [Nat.cast_choose_two] at lower
  have h : (13906:ℝ)≤N := by exact_mod_cast lo
  have prod := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) N)
  constructor
  · nlinarith only [cost,eqn,lower,h,prod]
  · exact_mod_cast (show (2:ℝ)≤(Retained N 12 F).card by nlinarith only [cost,eqn,lower,h,prod])

theorem actual_initial_preparation {N : ℕ} {F : Finset (Finset ℤ)}
    (hN : 13906≤N) (hhigh : N<2^14)
    (hF : Legal (Ground N) F) (hcard : B N≤F.card)
    (hcommon : ∃c∈Ground N,∀S∈Retained N 12 F,¬IsAP S→c∈S) :
    F.card≤B N ∨ ∃H : Finset (Finset ℤ),∃c L R : ℕ,∃P T : Finset ℤ,
      (H=F ∨ H=Family N F) ∧ H.card=F.card ∧ RootModel291012.Start N c L R H P T := by
  obtain ⟨c,hc,hroot⟩ := hcommon
  have hG := actual_retained_legal (r := 12) hF
  have hcase := CrossRootGap.actual_near_one_sided_reduction (e := 360) (by omega : 6 ≤ N)
    (smaller_cap (by omega) hhigh hc)
    ((HarmonicSharp39.actual_harmonic_tight N 14 hhigh).trans (by norm_num))
    (by exact_mod_cast (show 36*(360+18) ≤ N by omega))
    (by exact_mod_cast (show 144*(360+4) ≤ 5*N by omega)) hc hG hroot
    (retained hN hhigh hF hcard).1
  obtain ⟨H,hHF,hLH,hcardH,_hD,_hG,d,hd,hrootH,hcaseH⟩ :=
    actual_retained_right_orientation N 12 F c hF hc hroot hcase
  have hnearH : B N≤H.card := by omega
  rcases hcaseH with hstar | hright
  · have hb := FringeRetainedStar.actual_upper hN (by omega)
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
end JSP233.FringeStart
