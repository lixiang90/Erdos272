module

public import Erdos272.Counting.N2600.FrontierHeight
public import Erdos272.Counting.N67702.RootedStepTail67702
public import Erdos272.Counting.APCount41

@[expose] public section
namespace JSP233.FocalBudget
open StarCompletion StarResources30 CrossLine30 JointResources31 AffineLine30
open LowSteps32 FrontierHeight
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- Sum a signed credit over a selection of genuine step classes. The
unselected classes use the original one-pair budget. -/
private theorem sum_credits {N : ℕ} {c : ℤ} {F : Finset (Finset ℤ)}
    (hc : c ∈ Ground N) (legal : Legal (Ground N) F)
    (D : Finset ℤ) (credit : ℤ → ℝ)
    (active : D ⊆ APActiveSteps c (APLarge (RootPart F c)))
    (paid : ∀ d ∈ D, let U := StepClass (APLarge (RootPart F c)) (trueStep c) d
      (U.card : ℝ)+credit d ≤ (gcdStepPool c d U).card) :
    (F.card : ℝ)+∑ d ∈ D, credit d ≤
      (Avoiders F c).card+(CommonKernel (Ground N) F c).card+
      ((N-1).choose 2 : ℕ)+((N-1 : ℕ) : ℝ)/4 := by
  let A := APLarge (RootPart F c)
  have ap : ∀ S ∈ A, IsAP S := fun _ hs => (Finset.mem_filter.mp hs).2.1
  have root : Rooted A c := fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
  have large : ∀ S ∈ A, 4 ≤ S.card := fun _ hs => (Finset.mem_filter.mp hs).2.2
  have labels : D ⊆ StepLabels A (trueStep c) := fun _ hd => (Finset.mem_filter.mp (active hd)).1
  have each (d : ℤ) (hd : d ∈ StepLabels A (trueStep c)) :
      ((StepClass A (trueStep c) d).card : ℝ)+(if d ∈ D then credit d else 0) ≤
      (gcdStepPool c d (StepClass A (trueStep c) d)).card+
        (if d ∈ APActiveSteps c A then (1 : ℝ) else 0) := by
    by_cases sel : d ∈ D
    · rw [ite_eq_left sel,ite_eq_left (active sel)]
      have p := paid d sel
      change ((StepClass A (trueStep c) d).card : ℝ)+credit d ≤ _ at p
      linarith only [p]
    · rw [ite_eq_right sel,add_zero]
      exact_mod_cast actual_step_class_count c A ap root large d hd
  have all := Finset.sum_le_sum each
  have filter : (StepLabels A (trueStep c)).filter (fun d => d ∈ D)=D := by
    ext d
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hd => labels hd)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,filter] at all
  have a : (∑ d ∈ StepLabels A (trueStep c), ((StepClass A (trueStep c) d).card : ℝ))=A.card := by
    exact_mod_cast sum_stepClass_card A (trueStep c)
  have p : (∑ d ∈ StepLabels A (trueStep c),
      ((gcdStepPool c d (StepClass A (trueStep c) d)).card : ℝ))=(APResourcePool c A).card := by
    exact_mod_cast sum_stepPool_card c A (trueStep c) (actual_step_labels_positive c A ap root)
  have act : (∑ d ∈ StepLabels A (trueStep c),
      if d ∈ APActiveSteps c A then (1 : ℝ) else 0)=(APActiveSteps c A).card := by
    exact_mod_cast sum_active_indicator c A (trueStep c)
  rw [a,p,act] at all
  have raw := BudgetLoss31.actual_one_private_budget c (Ground N) F hc legal
  rw [ground_card] at raw
  have rawR : (F.card : ℝ)+(APResourcePool c A).card ≤
      (Avoiders F c).card+(CommonKernel (Ground N) F c).card+((N-1).choose 2 : ℕ)+(A.card : ℝ) := by
    exact_mod_cast raw
  have small := BudgetLoss31.actual_active_card_le N F c legal
  have four : 4*(APActiveSteps c A).card ≤ N-1 := by
    change (APActiveSteps c A).card ≤ (N-1)/4 at small
    omega
  have fourR : 4*((APActiveSteps c A).card : ℝ) ≤ (N-1 : ℕ) := by exact_mod_cast four
  linarith only [all,rawR,fourR]

/-- A fixed credit on the first 26 active steps suffices for the small kernel case. -/
theorem actual_budget {t v : ℝ} (ok : Fits t 0 0 v) {N c : ℕ} (hiN : N≤720896) {F : Finset (Finset ℤ)}
    (hc : (c : ℤ) ∈ Ground N) (legal : Legal (Ground N) F) :
    let A := APLarge (RootPart F (c : ℤ))
    let L := StarMidpoint67702.LowActive 26 (c : ℤ) A
    (F.card : ℝ)+t*(∑ d ∈ L, ((StepClass A (trueStep c) (d : ℤ)).card : ℝ)) ≤
      (Avoiders F (c : ℤ)).card+(CommonKernel (Ground N) F (c : ℤ)).card+
      ((N-1).choose 2 : ℕ)+((N-1 : ℕ) : ℝ)/4+26*v := by
  let A := APLarge (RootPart F (c : ℤ))
  let L := StarMidpoint67702.LowActive 26 (c : ℤ) A
  let D := L.image (fun d : ℕ => (d : ℤ))
  let x : ℝ := (c : ℝ)-1
  let cost (_d : ℕ) : ℝ := v
  let size (d : ℤ) : ℝ := (StepClass A (trueStep c) d).card
  let credit (d : ℤ) := t*size d-cost d.toNat
  have ground : ∀ S ∈ A, S ⊆ Ground N := fun S hs =>
    legal.1 S (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
  have ap : ∀ S ∈ A, IsAP S := fun _ hs => (Finset.mem_filter.mp hs).2.1
  have root : Rooted A (c : ℤ) := fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
  have large : ∀ S ∈ A, 4 ≤ S.card := fun _ hs => (Finset.mem_filter.mp hs).2.2
  have active (d : ℕ) (hd : d ∈ L) : (d : ℤ) ∈ APActiveSteps (c : ℤ) A :=
    (Finset.mem_filter.mp hd).2.1
  have sub : L ⊆ Finset.Icc 1 26 := by
    intro d hd
    have mem := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp
      (nat_labels_bound N (c : ℤ) A ground ap root large mem.1)).1,mem.2.2⟩
  have budget := sum_credits hc legal D credit (by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
    exact active i hi) (by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
    have dz : 0 < i := (Finset.mem_Icc.mp (sub hi)).1
    have p := actual_class ok hiN hc dz ground ap root large (active i hi)
    change (1+t)*size (i : ℤ) ≤ _+0*(x/i)^2+0*(x/i)+v at p
    change size (i : ℤ)+(t*size (i : ℤ)-cost (i : ℤ).toNat) ≤ _
    rw [Int.toNat_natCast]
    dsimp only [cost]
    linarith only [p])
  have sum : (∑ d ∈ D, credit d) =
      t*(∑ d ∈ L, size (d : ℤ))-(∑ d ∈ L, cost d) := by
    dsimp only [D]
    rw [Finset.sum_image (fun i _ j _ h => (Int.ofNat_inj.mp h))]
    simp only [credit,Int.toNat_natCast,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [sum] at budget
  have count : L.card ≤ 26 := (Finset.card_le_card sub).trans (by decide)
  have costs : (∑ d ∈ L, cost d) ≤ 26*v := by
    simp only [cost,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) ok.2.2.2.1
  change (F.card : ℝ)+t*(∑ d ∈ L, size (d : ℤ)) ≤ _
  linarith only [budget,costs]

#print axioms actual_budget
end
end JSP233.FocalBudget
