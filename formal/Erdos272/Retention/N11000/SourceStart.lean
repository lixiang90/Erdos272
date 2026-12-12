module

public import Erdos272.Retention.N11000.SourceStar

@[expose] public section
namespace JSP233.SourceStart
open StarCompletion APGeometry DenseDeletion40 HarmonicAbel29
open FamilyReflect43 OutsideEnvelope43 Reflect37 WitnessInterval43 CrossGap20258
open InitialPreparation109474 HarmonicLog55 RestrictedWitness44
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open CrossRootGap Straddling47 OneSided47

theorem retained {N : ℕ} {F : Finset (Finset ℤ)}
    (lo : 10000≤N) (hi : N<13906) (law : Legal (Ground N) F) (near : B N≤F.card) :
    (N:ℝ)^2/2-97*N ≤ (Retained N 12 F).card ∧ 2≤(Retained N 12 F).card := by
  have cost := FringeStart.deletion (by omega) (by omega) law
  have eqn : ((Retained N 12 F).card:ℝ)+(Deleted N 12 F).card=F.card := by
    exact_mod_cast actual_deletion_card_identity N 12 F
  have lower : (N.choose 2:ℝ)+1≤F.card := by
    exact_mod_cast (show N.choose 2+1≤F.card by unfold B at near; omega)
  rw [Nat.cast_choose_two] at lower
  have h : (10000:ℝ)≤N := by exact_mod_cast lo
  have prod := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) N)
  constructor
  · nlinarith only [cost,eqn,lower,h,prod]
  · exact_mod_cast (show (2:ℝ)≤(Retained N 12 F).card by nlinarith only [cost,eqn,lower,h,prod])

theorem actual_initial_preparation {N : ℕ} {F : Finset (Finset ℤ)}
    (hN : 10000≤N) (hhigh : N<13906)
    (hF : Legal (Ground N) F) (hcard : B N≤F.card)
    (hcommon : ∃c∈Ground N,∀S∈Retained N 12 F,¬IsAP S→c∈S) :
    F.card≤B N ∨ ∃H : Finset (Finset ℤ),∃c L R : ℕ,∃P T : Finset ℤ,
      (H=F ∨ H=Family N F) ∧ H.card=F.card ∧ RootModel291012.Start N c L R H P T := by
  obtain ⟨c,hc,hroot⟩ := hcommon
  have hG := actual_retained_legal (r := 12) hF
  have hcase := PowerStart.orient (by omega) hhigh hc hG hroot (retained hN hhigh hF hcard).1
  obtain ⟨H,hHF,hLH,hcardH,_hD,_hG,d,hd,hrootH,hcaseH⟩ :=
    actual_retained_right_orientation N 12 F c hF hc hroot hcase
  have hnearH : B N≤H.card := by omega
  rcases hcaseH with hstar | hright
  · have hb := SourceStar.actual_upper hN (by omega)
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
end JSP233.SourceStart
