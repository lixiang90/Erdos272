module

public import Erdos272.Graded.N294.GradeSquareHoles
import all Erdos272.Graded.N400.GradeSecant

@[expose] public section
namespace JSP233.GradeSquare
open StarCompletion APGeometry APCount41 APClasses88404 GradeMass GradeBlank
open GradeCorner (Clamped endpoints)
open SourceBridge208 FarCapacity112 FirstSparseCut20258
open GradeFour (four hitPrice)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {n t m r : ℕ} {F A : Finset (Finset ℤ)} {c x y : ℤ} {I J S : Finset ℤ}

open PrivatePairExistence Density41
variable {T : Finset ℤ} {z Y : ℕ} {x₀ : ℤ}

theorem bound (hi : n≤317) (law : Legal (Ground n) F)
    (cut : Cut n F m x₀ T) (root : ∀ S∈StepAP F 1,c∈S)
    (i : I∈StepAP F 1) (j : J∈StepAP F 1) (cover : span c t⊆I∩J)
    (width : n≤(I∪J).card+r) (cheap : 2*m≤r)
    (small : Y≤four F) (obs : Y≤z) :
    4*r*(inner F c t).card+4*Y≤ceiling4 (2*t+2) r (hitPrice n m) m z := by
  rcases (inner F c t).eq_empty_or_nonempty with e|ne
  · rw [e,Finset.card_empty,Nat.mul_zero,zero_add]
    unfold ceiling4
    dsimp only
    exact le_trans (show 4*Y≤4*z by omega) ((Nat.le_add_left ..).trans (le_max_left ..))
  obtain ⟨K,sub,B,big,space,inside,out⟩ := holes law root ne
  apply GradeBlank.ceiling_aux cheap big obs space
  let hit := fun S : Finset ℤ => (S∩K).Nonempty
  let R := F.filter fun S => ¬hit S
  have mid : four (F.filter hit)+K.card.choose 2*m≤K.card*hitPrice n m := by
    have next (x) (hx : x∈K) : ∃ V⊆Ground n,x∉V ∧ V.card≤m ∧
        ∀ S∈F.filter hit,(S∩V).Nonempty := by
        obtain ⟨V,hv,skip,small⟩ := cut.crooked x (sub hx)
        have mem := (Finset.mem_filter.mp hv).1
        refine ⟨V,law.1 V mem,skip,small,?_⟩
        intro S hs
        obtain ⟨i,t⟩ := Finset.mem_filter.mp hs
        have ne : S.Nonempty := t.mono Finset.inter_subset_left
        have vt := meets_of_mem law i ne V mem
        rwa [Finset.inter_comm]
    have all : ∀ S∈F.filter hit,(S∩K).Nonempty := fun _ h => (Finset.mem_filter.mp h).2
    unfold hitPrice
    exact GradeFourth.double law (Finset.filter_subset hit F) (by omega) sub all next
  let marker := Clamped 1
  have cap (p) (hp : p∈B) : four (R.filter (marker p))≤r := by
    obtain ⟨a,b,l,h⟩ := inside p hp
    have pay := intervalPair law i j (Finset.mem_inter.mpr ⟨root I i,root J j⟩) (cover a) (cover b) l h
      ((show R.filter (marker p)⊆R from Finset.filter_subset ..).trans (Finset.filter_subset _ _))
      (fun _ u => (Finset.mem_filter.mp u).2)
    omega
  have rest : four R≤B.card*r := by
    have up := Finset.sum_le_sum cap
    rw [Finset.sum_const,smul_eq_mul] at up
    refine le_trans ?_ up
    unfold four
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun S hs => ?_
    obtain ⟨i,h⟩ := Finset.mem_filter.mp hs
    obtain ⟨p,hp,ok⟩ := out _ i h
    exact le_trans (le_of_eq (ite_eq_left (show marker p S from ok)).symm)
      (Finset.single_le_sum (f:=fun t => if marker t S then min 4 (Defect S) else 0)
        (fun _ _ => Nat.zero_le _) hp)
  unfold four at *
  refine (Nat.add_le_add_right small _).trans ?_
  rw [←Finset.sum_filter_add_sum_filter_not F hit,add_right_comm]
  exact Nat.add_le_add mid rest

end JSP233.GradeSquare
