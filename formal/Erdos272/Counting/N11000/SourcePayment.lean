module

public import Erdos272.Counting.N11000.SourceExtent

@[expose] public section
namespace JSP233.SourceStar
open StarCompletion StarResources30 CrossLine30 JointResources31 LowSteps32
open StarMidpoint67702 APGeometry
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- Sum the surplus over the disjoint step classes, allowing a fixed
deduction even from the smaller classes. -/
theorem paid (m : ℕ) {N : ℕ} {c : ℤ} {F : Finset (Finset ℤ)}
    (hc : c ∈ Ground N) (hF : Legal (Ground N) F) :
    let A := APLarge (RootPart F c)
    let total := ∑ d∈LowActive m c A, ((StepClass A (trueStep c) (d:ℤ)).card:ℝ)
    (F.card:ℝ)+(total-(m:ℝ)*250000)/21≤(Avoiders F c).card+
      (CommonKernel (Ground N) F c).card+((N-1).choose 2:ℕ)+((N-1:ℕ):ℝ)/4 := by
  let A := APLarge (RootPart F c)
  let L := LowActive m c A
  let D := L.image (fun d:ℕ=>(d:ℤ))
  have hAP : ∀S∈A,IsAP S := fun S hS => (Finset.mem_filter.mp hS).2.1
  have hroot : Rooted A c := fun S hS => (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
  have hlarge : ∀S∈A,4≤S.card := fun S hS => (Finset.mem_filter.mp hS).2.2
  have hground : ∀S∈A,S⊆Ground N := fun S hS =>
    hF.1 S (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
  have hD : D⊆APActiveSteps c A := by
    intro d hd
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hd
    exact (Finset.mem_filter.mp he).2.1
  have hsub : L⊆Finset.Icc 1 m := by
    intro d hd
    have hdata := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp (nat_labels_bound N c A hground hAP hroot hlarge hdata.1)).1,
       hdata.2.2⟩
  have hcard : L.card≤m := by simpa using Finset.card_le_card hsub
  have hcount : (D.card : ℝ) ≤ m := by exact_mod_cast (Finset.card_image_le.trans hcard : D.card≤m)
  have hlabels : D⊆StepLabels A (trueStep c) := by
    intro d hd
    exact (Finset.mem_filter.mp (hD hd)).1
  let loss : ℤ→ℝ := fun d => if d∈D then (((StepClass A (trueStep c) d).card:ℝ)-250000)/21 else 0
  have hpoint : ∀d∈StepLabels A (trueStep c),
      ((StepClass A (trueStep c) d).card:ℝ)+loss d≤
        (AffineLine30.gcdStepPool c d (StepClass A (trueStep c) d)).card+
          (if d∈APActiveSteps c A then (1:ℝ) else 0) := by
    intro d hd
    have base := actual_step_class_count c A hAP hroot hlarge d hd
    have bound : ((StepClass A (trueStep c) d).card:ℝ)≤
        (AffineLine30.gcdStepPool c d (StepClass A (trueStep c) d)).card+
          (if d∈APActiveSteps c A then (1:ℝ) else 0) := by exact_mod_cast base
    by_cases mark : d∈D
    · simp only [loss,if_pos mark]
      by_cases big : 250000<(StepClass A (trueStep c) d).card
      · obtain ⟨_,hl,hr⟩ := Finset.mem_filter.mp (hD mark)
        have hp := actual_step_labels_positive c A hAP hroot d hd
        have hs := affine_surplus c d hp _ (actual_step_class_representation c A hAP hroot hlarge d) hl hr big
        rw [ite_eq_left (hD mark)]
        linarith only [hs]
      · have le : ((StepClass A (trueStep c) d).card:ℝ)≤250000 := by exact_mod_cast (le_of_not_gt big)
        linarith only [le,bound]
    · simpa only [loss,if_neg mark,add_zero] using bound
  have hs := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hs
  have hsumA : (∑d∈StepLabels A (trueStep c),((StepClass A (trueStep c) d).card:ℝ))=A.card := by
    exact_mod_cast sum_stepClass_card A (trueStep c)
  have hsumP : (∑d∈StepLabels A (trueStep c),
      ((AffineLine30.gcdStepPool c d (StepClass A (trueStep c) d)).card:ℝ))=
        (APResourcePool c A).card := by
    exact_mod_cast sum_stepPool_card c A (trueStep c)
      (actual_step_labels_positive c A hAP hroot)
  have hsumI : (∑d∈StepLabels A (trueStep c),
      if d∈APActiveSteps c A then (1:ℝ) else 0)=(APActiveSteps c A).card := by
    exact_mod_cast sum_active_indicator c A (trueStep c)
  have hfilter : (StepLabels A (trueStep c)).filter (fun d=>d∈D)=D := by
    ext d
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hd => hlabels hd)
  have same : (∑d∈D,((StepClass A (trueStep c) d).card:ℝ))=
      ∑d∈L,((StepClass A (trueStep c) (d:ℤ)).card:ℝ) := by
    dsimp only [D]
    rw [Finset.sum_image]
    intro i _ j _ hij
    change (i:ℤ)=(j:ℤ) at hij
    exact_mod_cast hij
  have hsumL : (∑d∈StepLabels A (trueStep c),loss d)=
      ((∑d∈L,((StepClass A (trueStep c) (d:ℤ)).card:ℝ))-(D.card:ℝ)*250000)/21 := by
    simp only [loss,←Finset.sum_filter,hfilter,←Finset.sum_div,Finset.sum_sub_distrib,
      Finset.sum_const,nsmul_eq_mul,same]
  rw [hsumA,hsumP,hsumI,hsumL] at hs
  have hb := BudgetLoss31.actual_one_private_budget c (Ground N) F hc hF
  rw [ground_card] at hb
  have hbR : (F.card:ℝ)+(APResourcePool c A).card≤
      (Avoiders F c).card+(CommonKernel (Ground N) F c).card+
        ((N-1).choose 2:ℕ)+(A.card:ℝ) := by exact_mod_cast hb
  have ha := BudgetLoss31.actual_active_card_le N F c hF
  change (APActiveSteps c A).card≤(N-1)/4 at ha
  have haR : ((APActiveSteps c A).card:ℝ)≤((N-1:ℕ):ℝ)/4 := by
    have h4 : 4*(APActiveSteps c A).card≤N-1 := by omega
    have h4R : (4:ℝ)*(APActiveSteps c A).card≤((N-1:ℕ):ℝ) := by exact_mod_cast h4
    linarith only [h4R]
  change (F.card:ℝ)+((∑d∈L,((StepClass A (trueStep c) (d:ℤ)).card:ℝ))-(m:ℝ)*250000)/21≤_
  linarith only [hs,hbR,haR,hcount]

#print axioms paid
end
end JSP233.SourceStar
