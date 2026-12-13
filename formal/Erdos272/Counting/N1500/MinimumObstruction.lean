module

public import Erdos272.Retention.N1500.MinimumAvoiders
public import Erdos272.Retention.N1500.MinimumTail
public import Erdos272.Counting.N1500.MinimumOdd
public import Erdos272.Counting.N2600.FrontierBudget

@[expose] public section
namespace JSP233.MinimumObstruction
open StarCompletion StarResources30 CrossLine30 JointResources31 PrivatePairExistence
open HarmonicAbel29 DenseDeletion40
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

private theorem rooted_partition {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 19 ≤ N) (legal : Legal (Ground N) F) :
    F.card ≤ (RootPart (CrookedMembers F) c).card+(Avoiders F c).card+
      (APLarge (RootPart F c)).card+2*N := by
  let G := RootPart F c
  let A := G.filter IsAP
  let H := A.filter (fun S => ¬4 ≤ S.card)
  have hF : H ⊆ F := (Finset.filter_subset _ _).trans
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have legalH : Legal (Ground N) H :=
    ⟨fun S hS => legal.1 S (hF hS),fun S hS T hT => legal.2 S (hF hS) T (hF hT)⟩
  have short := ShortAP208.actual_small_AP_family_count lo legalH
    (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2)
    (fun _ hs => by have h := (Finset.mem_filter.mp hs).2; omega)
  have crooked : G.filter (fun S => ¬IsAP S)=RootPart (CrookedMembers F) c := by
    ext S
    simp only [G,RootPart,CrookedMembers,Finset.mem_filter]
    tauto
  have ap : A.filter (fun S => 4 ≤ S.card) = APLarge G := by
    ext S
    simp [A,APLarge,and_assoc]
  have p := Finset.card_filter_add_card_filter_not (s := G) IsAP
  rw [crooked] at p
  have p' := Finset.card_filter_add_card_filter_not (s := A) (fun S => 4 ≤ S.card)
  rw [ap] at p'
  have all := root_avoider_card_partition F c
  change A.card+_=G.card at p
  change (APLarge G).card+H.card=A.card at p'
  change G.card+_=F.card at all
  change F.card ≤ _+_+(APLarge G).card+_
  omega

set_option maxHeartbeats 1600000 in
/-- Necessary inequality on the original family. The only two counts on
the right are rooted crooked members and root-avoiding progressions. -/
theorem actual {N c : ℕ} {F : Finset (Finset ℤ)} (lo : 1500 ≤ N) (hi : N < 1600)
    (hc : (c : ℤ) ∈ Ground N) (legal : Legal (Ground N) F) (near : B N ≤ F.card)
    (root : ∀ S ∈ Retained N 12 F, ¬IsAP S → (c : ℤ) ∈ S) :
  ((1/2-1/242)*(N : ℝ)^2 ≤ ((RootPart (CrookedMembers F) (c : ℤ)).card : ℝ)+
      5*((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ)+(19)*N+(61/250)*(c : ℝ)^2+110*c+
      5*(RootModel291012.Omitted N c F).card) ∧
  ((1/2-1/242)*(N : ℝ)^2 ≤ ((RootPart (CrookedMembers F) (c : ℤ)).card : ℝ)+
      4*((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ)+(19)*N+(327/500)*(c : ℝ)^2+93*c+
      4*(RootModel291012.Omitted N c F).card) ∧
  (¬ExclusiveExterior.EvenRoot F c → (1/2-1/242)*(N : ℝ)^2 ≤ ((RootPart (CrookedMembers F) (c : ℤ)).card : ℝ)+
      4*((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ)+(19)*N+(49/100)*(c : ℝ)^2+54*c+
      4*(RootModel291012.Omitted N c F).card) ∧
  ((1/2-1/242)*(N : ℝ)^2 ≤ ((RootPart (CrookedMembers F) (c : ℤ)).card : ℝ)+
      (17/3)*((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ)+20*N+122*c+
      (17/3)*(RootModel291012.Omitted N c F).card) := by
  let A := APLarge (RootPart F (c : ℤ))
  let q := (Avoiders F (c : ℤ)).card
  let k := (CommonKernel (Ground N) F (c : ℤ)).card
  let C := (RootPart (CrookedMembers F) (c : ℤ)).card
  let n : ℝ := (N-1 : ℕ)
  let s := ∑ d ∈ StarMidpoint67702.LowActive 60 (c : ℤ) A,
    ((StepClass A (trueStep c) (d : ℤ)).card : ℝ)
  have ground : ∀ S ∈ A, S ⊆ Ground N := fun S hS =>
    legal.1 S (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
  have tail := MinimumTail.actual_AP_total N lo (c : ℤ) A ground
    (fun _ hs => (Finset.mem_filter.mp hs).2.1)
    (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2)
    (fun _ hs => (Finset.mem_filter.mp hs).2.2) hc
  norm_num only [Nat.cast_ofNat] at tail
  change (A.card : ℝ) ≤ s+n^2/242+2*n*Harmonic ((N-1)/3)-(2/5)*n at tail
  have hH : Harmonic ((N-1)/3) ≤ 694/100 := by
    have pre := HarmonicSharp39.actual_harmonic_tight 511 9 (by decide)
    have h := RootHeight20258.harmonic_tangent ((N-1)/3) 512 (by decide)
    norm_num only [Nat.reduceSub,Nat.cast_ofNat] at h pre
    linarith only [h,pre,show (((N-1)/3:ℕ):ℝ)≤566 by exact_mod_cast (show (N-1)/3≤566 by omega)]
  have harm := mul_le_mul_of_nonneg_left hH (show 0 ≤ 2*n by dsimp [n]; positivity)
  have kN : (k : ℝ) ≤ N := by
    exact_mod_cast ((Finset.card_le_card (kernel_subset_ambient (Ground N) F (c : ℤ))).trans_eq (ground_card N))
  have low : (N.choose 2 : ℝ) ≤ F.card := by
    exact_mod_cast (show N.choose 2 ≤ F.card by unfold B at near; omega)
  have stronger := RawEndpoint113.original_quarter_card_lower (by omega : 1≤N) near
  have p : (F.card : ℝ) ≤ C+q+A.card+2*(N : ℝ) := by
    exact_mod_cast rooted_partition (c := (c : ℤ)) (by omega : 19 ≤ N) legal
  have ap : (Avoiders F (c : ℤ)).filter IsAP = Avoiders (F.filter IsAP) (c : ℤ) := by
    ext S
    simp only [Avoiders,Finset.mem_filter]
    tauto
  have bad : (Avoiders F (c : ℤ)).filter (fun S => ¬IsAP S) =
      (CrookedMembers F).filter (fun S => (c : ℤ) ∉ S) := by
    ext S
    simp only [CrookedMembers,Avoiders,Finset.mem_filter]
    tauto
  have split := Finset.card_filter_add_card_filter_not (s := Avoiders F (c : ℤ)) IsAP
  rw [ap,bad] at split
  have exactQ : (q:ℝ) = (Avoiders (F.filter IsAP) (c : ℤ)).card+((RootModel291012.Omitted N c F).card:ℝ) := by
    unfold RootModel291012.Omitted
    rw [←RootModel291012.avoiding_eq_omitted root]
    rw [show F.filter (fun S => ¬IsAP S ∧ (c:ℤ)∉S) = (CrookedMembers F).filter (fun S => (c:ℤ)∉S) by
      ext; simp [CrookedMembers,and_assoc]]
    exact_mod_cast split.symm
  have nr : n = (N : ℝ)-1 := by dsimp only [n]; rw [Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]
  have b := FrontierBudget.actual_budget
    (show FrontierHeight.Fits (1/4) (365/10000) (293/50) 18 by norm_num [FrontierHeight.Fits])
    (by omega : N≤720896) hc legal
  change (F.card : ℝ)+(1/4)*s ≤ q+k+((N-1).choose 2 : ℕ)+n/4+_ at b
  rw [Nat.cast_choose_two] at low b
  change (F.card : ℝ)+(1/4)*s ≤ q+k+n*(n-1)/2+n/4+_ at b
  have b' := FrontierBudget.actual_budget
    (show FrontierHeight.Fits (1/3) (653/5000) (659/100) 18 by norm_num [FrontierHeight.Fits])
    (by omega : N≤720896) hc legal
  change (F.card : ℝ)+(1/3)*s ≤ q+k+((N-1).choose 2 : ℕ)+n/4+_ at b'
  rw [Nat.cast_choose_two] at b'
  change (F.card : ℝ)+(1/3)*s ≤ q+k+n*(n-1)/2+n/4+_ at b'
  have b6 := FrontierBudget.actual_budget
    (show FrontierHeight.Fits (3/14) 0 (556/100) 18 by norm_num [FrontierHeight.Fits])
    (by omega : N≤720896) hc legal
  change (F.card : ℝ)+(3/14)*s ≤ q+k+((N-1).choose 2 : ℕ)+n/4+_ at b6
  rw [Nat.cast_choose_two] at b6
  change (F.card : ℝ)+(3/14)*s ≤ q+k+n*(n-1)/2+n/4+_ at b6
  rw [nr] at b b' b6 tail harm
  unfold FrontierBudget.debt at b b' b6
  dsimp only [C] at p
  have nlo : (1500:ℝ)≤N := by exact_mod_cast lo
  have cp := Nat.cast_nonneg (α:=ℝ) c
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [low,stronger,b,tail,harm,p,kN,exactQ,nlo,cp,sq_nonneg (c:ℝ)]
  · linarith only [low,stronger,b',tail,harm,p,kN,exactQ,nlo,cp,sq_nonneg (c:ℝ)]
  · intro no
    have bodd := MinimumOdd.actual_budget
      (show FrontierHeight.Fits (1/3) (653/5000) (659/100) 18 by norm_num [FrontierHeight.Fits])
      (by omega : N≤720896) hc legal no
    change (F.card : ℝ)+(1/3)*s ≤ q+k+((N-1).choose 2 : ℕ)+n/4+_ at bodd
    rw [Nat.cast_choose_two] at bodd
    change (F.card : ℝ)+(1/3)*s ≤ q+k+n*(n-1)/2+n/4+_ at bodd
    rw [nr] at bodd
    unfold MinimumOdd.debt at bodd
    linarith only [low,stronger,bodd,tail,harm,p,kN,exactQ,nlo,cp,sq_nonneg (c:ℝ)]
  · linarith only [low,stronger,b6,tail,harm,p,kN,exactQ,nlo,cp]

#print axioms actual
end
end JSP233.MinimumObstruction
