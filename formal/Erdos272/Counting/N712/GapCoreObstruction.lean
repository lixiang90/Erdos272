module

public import Erdos272.Retention.N712.GapCoreAvoiders
public import Erdos272.Counting.N67702.ReaddedShort67702
public import Erdos272.Retention.N712.GapCoreTail
public import Erdos272.Counting.N1500.MinimumOdd
public import Erdos272.Counting.N2600.FrontierBudget

@[expose] public section
namespace JSP233.GapCoreObstruction
open StarCompletion StarResources30 CrossLine30 JointResources31 PrivatePairExistence
open HarmonicAbel29 DenseDeletion40 APPrepare49 RootModel291012
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

private theorem rooted_partition {F : Finset (Finset ℤ)} {c : ℤ} :
    F.card ≤ (RootPart (CrookedMembers F) c).card+(Avoiders F c).card+
      (APLarge (RootPart F c)).card+(SmallAP F).card := by
  let G := RootPart F c
  let A := G.filter IsAP
  let H := A.filter (fun S => ¬4 ≤ S.card)
  have hF : H ⊆ F := (Finset.filter_subset _ _).trans
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have short : H.card ≤ (SmallAP F).card := by
    apply Finset.card_le_card
    intro S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hF hS,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2⟩,(Finset.mem_filter.mp hS).2⟩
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

def Price (N c L R t : ℕ) (F : Finset (Finset ℤ)) (f g j Z : ℝ) : Prop :=
  (1/2-1/242)*(N:ℝ)^2≤((RootPart (CrookedMembers F) (c:ℤ)).card:ℝ)+
    f*((Avoiders (F.filter IsAP) (c:ℤ)).card:ℝ)+Z*N+j*(c:ℝ)^2+g*c+f*(RootModel291012.Omitted N c F).card-
      (3/2)*L-((N:ℝ)-R)+c-(24/10)*((607-(t:ℝ))/1000)*N

structure Costs (N c L R t : ℕ) (F : Finset (Finset ℤ)) : Prop where
  low : Price N c L R t F (17/5) (-761/100) (1017/1000) (1306/100)
  high : Price N c L R t F (49/10) (252/100) (347/1000) (1306/100)
  odd : ¬ExclusiveExterior.EvenRoot F c → Price N c L R t F (7/2) (-749/100) (710/1000) (1216/100)
  narrow : ¬ExclusiveExterior.EvenRoot F c → Price N c L R t F 4 (-550/100) (529/1000) (1216/100)

set_option maxHeartbeats 1800000 in
/-- Necessary inequality on the original family. The only two counts on
the right are rooted crooked members and root-avoiding progressions. -/
theorem actual {N c L R t : ℕ} {P T : Finset ℤ} {F : Finset (Finset ℤ)} (lo : 712 ≤ N) (hi : N < 724)
    (side : 100*c<54*N) (ker : 1000*(CommonKernel (Ground N) F (c:ℤ)).card≤t*N)
    (g : Start N c L R F P T) (u : t≤607) :
    Costs N c L R t F := by
  have legal := g.legal
  have hc := g.root_mem
  have near := g.near_card
  have root := g.root
  let A := APLarge (RootPart F (c : ℤ))
  let q := (Avoiders F (c : ℤ)).card
  let k := (CommonKernel (Ground N) F (c : ℤ)).card
  let C := (RootPart (CrookedMembers F) (c : ℤ)).card
  let n : ℝ := (N-1 : ℕ)
  let s := ∑ d ∈ StarMidpoint67702.LowActive 60 (c : ℤ) A,
    (((StepClass A (trueStep c) (d : ℤ)).card : ℝ)-OffsetBudget.rebate ((c:ℝ)-1)*((c:ℝ)-1)/d)
  have ground : ∀ S ∈ A, S ⊆ Ground N := fun S hS =>
    legal.1 S (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
  have tail := GapCoreTail.actual_AP_total N lo hi (c : ℤ) (by exact_mod_cast side) A ground
    (fun _ hs => (Finset.mem_filter.mp hs).2.1)
    (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2)
    (fun _ hs => (Finset.mem_filter.mp hs).2.2) hc
  norm_num only [Nat.cast_ofNat] at tail
  have lc : (LowSteps32.leftCapacity (c:ℤ):ℝ)=(c:ℝ)-1 := by
    have ci := (mem_ground N (c:ℤ)).mp hc
    have he : LowSteps32.leftCapacity (c:ℤ)=c-1 := by unfold LowSteps32.leftCapacity; omega
    rw [he,Nat.cast_sub (by omega : 1≤c),Nat.cast_one]
  rw [lc] at tail
  change (A.card : ℝ) ≤ s+n^2/242+523/50*n-749/100*((c:ℝ)-1)+60 at tail
  have kN : 1000*(k:ℝ) ≤ (t:ℝ)*N := by exact_mod_cast ker
  have low : (N.choose 2 : ℝ) ≤ F.card := by
    exact_mod_cast (show N.choose 2 ≤ F.card by unfold B at near; omega)
  have stronger := RawEndpoint113.original_quarter_card_lower (by omega : 1≤N) near
  have short := ReaddedShort67702.actual_small_twoend hc g.root_left g.left_right
    g.right_ground legal (Finset.mem_sdiff.mp g.right_member).1 g.right_avoids g.right_lower
    (Finset.mem_sdiff.mp g.left_member).1 g.left_avoids g.left_upper (by
      intro S hS
      obtain ⟨mem,_,sz⟩ := actual_small_AP_member hS
      by_contra miss
      have := GapCoreRoot.actual_omitter_size lo hi legal near root mem miss
      omega)
  have part : (F.card:ℝ)≤C+q+A.card+(SmallAP F).card := by
    exact_mod_cast rooted_partition (F:=F) (c:=(c:ℤ))
  have p : (F.card:ℝ)≤C+q+A.card+(3/2)*N-(3/2)*L-((N:ℝ)-R)+c+1 := by
    linarith only [part,short]
  have uk := mul_le_mul_of_nonneg_right (show (t:ℝ)≤607 by exact_mod_cast u)
    (Nat.cast_nonneg (α:=ℝ) N)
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
  rw [Nat.cast_choose_two] at low
  rw [nr] at tail
  dsimp only [C] at p
  have nlo : (712:ℝ)≤N := by exact_mod_cast lo
  have cp := Nat.cast_nonneg (α:=ℝ) c
  refine ⟨?_,?_,?_,?_⟩
  · have b := OffsetBudget.actual_budget
      (show DescentHeight.Fits (5/12) (2360/10000) (3503/1000) (77/10) by norm_num [DescentHeight.Fits])
      (by norm_num) (by omega : N≤1263) hc legal false (by simp)
    change (F.card : ℝ)+(5/12)*s ≤ q+k+((N-1).choose 2 : ℕ)+n/4+_ at b
    rw [Nat.cast_choose_two] at b
    change (F.card : ℝ)+(5/12)*s ≤ q+k+n*(n-1)/2+n/4+_ at b
    rw [nr] at b
    simp only [Bool.false_eq_true,ite_false,OffsetBudget.debt,OffsetBudget.rebate] at b
    unfold Price
    linarith only [low,stronger,b,tail,p,kN,exactQ,nlo,cp,sq_nonneg (c:ℝ),uk]
  · have b := OffsetBudget.actual_budget
      (show DescentHeight.Fits (10/39) (422/10000) (2637/1000) (70/10) by norm_num [DescentHeight.Fits])
      (by norm_num) (by omega : N≤1263) hc legal false (by simp)
    change (F.card : ℝ)+(10/39)*s ≤ q+k+((N-1).choose 2 : ℕ)+n/4+_ at b
    rw [Nat.cast_choose_two] at b
    change (F.card : ℝ)+(10/39)*s ≤ q+k+n*(n-1)/2+n/4+_ at b
    rw [nr] at b
    simp only [Bool.false_eq_true,ite_false,OffsetBudget.debt,OffsetBudget.rebate] at b
    unfold Price
    linarith only [low,stronger,b,tail,p,kN,exactQ,nlo,cp,sq_nonneg (c:ℝ),uk]
  · intro no
    have b := OffsetBudget.actual_budget
      (show DescentHeight.Fits (2/5) (2138/10000) (3409/1000) (76/10) by norm_num [DescentHeight.Fits])
      (by norm_num) (by omega : N≤1263) hc legal true (fun _ => no)
    change (F.card : ℝ)+(2/5)*s ≤ q+k+((N-1).choose 2 : ℕ)+n/4+_ at b
    rw [Nat.cast_choose_two] at b
    change (F.card : ℝ)+(2/5)*s ≤ q+k+n*(n-1)/2+n/4+_ at b
    rw [nr] at b
    simp only [ite_true,MinimumOdd.debt,OffsetBudget.rebate] at b
    unfold Price
    linarith only [low,stronger,b,tail,p,kN,exactQ,nlo,cp,sq_nonneg (c:ℝ),uk]
  · intro no
    have b := OffsetBudget.actual_budget
      (show DescentHeight.Fits (1/3) (1297/10000) (3042/1000) (73/10) by norm_num [DescentHeight.Fits])
      (by norm_num) (by omega : N≤1263) hc legal true (fun _ => no)
    change (F.card : ℝ)+(1/3)*s ≤ q+k+((N-1).choose 2 : ℕ)+n/4+_ at b
    rw [Nat.cast_choose_two] at b
    change (F.card : ℝ)+(1/3)*s ≤ q+k+n*(n-1)/2+n/4+_ at b
    rw [nr] at b
    simp only [ite_true,MinimumOdd.debt,OffsetBudget.rebate] at b
    unfold Price
    linarith only [low,stronger,b,tail,p,kN,exactQ,nlo,cp,sq_nonneg (c:ℝ),uk]

#print axioms actual
end
end JSP233.GapCoreObstruction
