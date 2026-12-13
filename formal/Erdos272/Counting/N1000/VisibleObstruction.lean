module

public import Erdos272.Counting.N1200.DescentBudget
public import Erdos272.Retention.N1000.VisibleAvoiders
public import Erdos272.Retention.N1000.VisibleTail
public import Erdos272.Counting.N1500.MinimumOdd
public import Erdos272.Counting.N2600.FrontierBudget

@[expose] public section
namespace JSP233.VisibleObstruction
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
theorem actual {N c : ℕ} {F : Finset (Finset ℤ)} (lo : 1000 ≤ N) (hi : N < 1050)
    (side : 100*c<54*N) (ker : 1000*(CommonKernel (Ground N) F (c:ℤ)).card≤607*N)
    (hc : (c : ℤ) ∈ Ground N) (legal : Legal (Ground N) F) (near : B N ≤ F.card)
    (root : ∀ S ∈ Retained N 12 F, ¬IsAP S → (c : ℤ) ∈ S) :
  ((1/2-1/242)*(N : ℝ)^2 ≤ ((RootPart (CrookedMembers F) (c : ℤ)).card : ℝ)+
      5*((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ)+(1316/100)*N+(6/25)*(c : ℝ)^2+42*c+
      5*(RootModel291012.Omitted N c F).card) ∧
  ((1/2-1/242)*(N : ℝ)^2 ≤ ((RootPart (CrookedMembers F) (c : ℤ)).card : ℝ)+
      4*((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ)+(1316/100)*N+(13/20)*(c : ℝ)^2+36*c+
      4*(RootModel291012.Omitted N c F).card) ∧
  (¬ExclusiveExterior.EvenRoot F c → (1/2-1/242)*(N : ℝ)^2 ≤ ((RootPart (CrookedMembers F) (c : ℤ)).card : ℝ)+
      4*((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ)+(1316/100)*N+(61/125)*(c : ℝ)^2+18*c+
      4*(RootModel291012.Omitted N c F).card) ∧
  ((1/2-1/242)*(N : ℝ)^2 ≤ ((RootPart (CrookedMembers F) (c : ℤ)).card : ℝ)+
      (17/3)*((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ)+(1316/100)*N+46*c+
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
  have tail := VisibleTail.actual_AP_total N lo hi (c : ℤ) (by exact_mod_cast side) A ground
    (fun _ hs => (Finset.mem_filter.mp hs).2.1)
    (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2)
    (fun _ hs => (Finset.mem_filter.mp hs).2.2) hc
  norm_num only [Nat.cast_ofNat] at tail
  have lc : (LowSteps32.leftCapacity (c:ℤ):ℝ)=(c:ℝ)-1 := by
    have ci := (mem_ground N (c:ℤ)).mp hc
    have he : LowSteps32.leftCapacity (c:ℤ)=c-1 := by unfold LowSteps32.leftCapacity; omega
    rw [he,Nat.cast_sub (by omega : 1≤c),Nat.cast_one]
  rw [lc] at tail
  change (A.card : ℝ) ≤ s+n^2/242+52/5*n-749/100*((c:ℝ)-1)+60 at tail
  have kN : 1000*(k:ℝ) ≤ 607*N := by exact_mod_cast ker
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
  have b := DescentBudget.actual_budget
    (show DescentHeight.Fits (1/4) (353/10000) (261/100) 8 by norm_num [DescentHeight.Fits])
    (by omega : N≤1263) hc legal false (by simp)
  change (F.card : ℝ)+(1/4)*s ≤ q+k+((N-1).choose 2 : ℕ)+n/4+_ at b
  rw [Nat.cast_choose_two] at low b
  change (F.card : ℝ)+(1/4)*s ≤ q+k+n*(n-1)/2+n/4+_ at b
  have b' := DescentBudget.actual_budget
    (show DescentHeight.Fits (1/3) (1297/10000) (305/100) 8 by norm_num [DescentHeight.Fits])
    (by omega : N≤1263) hc legal false (by simp)
  change (F.card : ℝ)+(1/3)*s ≤ q+k+((N-1).choose 2 : ℕ)+n/4+_ at b'
  rw [Nat.cast_choose_two] at b'
  change (F.card : ℝ)+(1/3)*s ≤ q+k+n*(n-1)/2+n/4+_ at b'
  have b6 := DescentBudget.actual_budget
    (show DescentHeight.Fits (3/14) 0 (243/100) 8 by norm_num [DescentHeight.Fits])
    (by omega : N≤1263) hc legal false (by simp)
  change (F.card : ℝ)+(3/14)*s ≤ q+k+((N-1).choose 2 : ℕ)+n/4+_ at b6
  rw [Nat.cast_choose_two] at b6
  change (F.card : ℝ)+(3/14)*s ≤ q+k+n*(n-1)/2+n/4+_ at b6
  rw [nr] at b b' b6 tail
  simp only [Bool.false_eq_true,ite_false,DescentBudget.debt] at b b' b6
  dsimp only [C] at p
  have nlo : (1000:ℝ)≤N := by exact_mod_cast lo
  have cp := Nat.cast_nonneg (α:=ℝ) c
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [low,stronger,b,tail,p,kN,exactQ,nlo,cp,sq_nonneg (c:ℝ)]
  · linarith only [low,stronger,b',tail,p,kN,exactQ,nlo,cp,sq_nonneg (c:ℝ)]
  · intro no
    have bodd := DescentBudget.actual_budget
      (show DescentHeight.Fits (1/3) (1297/10000) (305/100) 8 by norm_num [DescentHeight.Fits])
      (by omega : N≤1263) hc legal true (fun _ => no)
    change (F.card : ℝ)+(1/3)*s ≤ q+k+((N-1).choose 2 : ℕ)+n/4+_ at bodd
    rw [Nat.cast_choose_two] at bodd
    change (F.card : ℝ)+(1/3)*s ≤ q+k+n*(n-1)/2+n/4+_ at bodd
    rw [nr] at bodd
    simp only [ite_true,MinimumOdd.debt] at bodd
    linarith only [low,stronger,bodd,tail,p,kN,exactQ,nlo,cp,sq_nonneg (c:ℝ)]
  · linarith only [low,stronger,b6,tail,p,kN,exactQ,nlo,cp]

#print axioms actual
end
end JSP233.VisibleObstruction
