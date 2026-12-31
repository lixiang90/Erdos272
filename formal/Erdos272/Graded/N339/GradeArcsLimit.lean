module

public import Erdos272.Graded.N339.GradeArcsMass
import all Erdos272.Graded.N400.GradeTier
import all Erdos272.Graded.N400.GradeWeight
import all Erdos272.Graded.N400.GradeRelay

@[expose] public section
namespace JSP233.GradeArcs
open StarCompletion GradeMass GradeWindow GradeBlock GradePivot GradeTier
open FirstSparseCut20258 PrivatePairExistence Density41 SparseSmall39
open GradeRange (ceilingZ)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {a b N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

def prices (m n : ℕ) : List Caps :=
  [⟨ceiling n m,m,0⟩,⟨ceilingZ (GradeOmit.adjusted n m) m (m-1),n,0⟩,
   ⟨GradeLow.ceiling (GradeOmit.adjusted n m) m (m-1),GradePacking.threshold n m (m-1) 4,0⟩,
   ⟨min (GradeLow.ceiling (GradeOmit.adjusted n m) m (m-1)) (GradeCrowd.limit (GradeOmit.adjusted n m) m (m-1)),DegreeBudget n m,0⟩]

abbrev Terminal (a b m : ℕ) := GradeOmit.Band a b (m-1) (m-1) m (prices m)

theorem eligible (lo : 290≤N) (hi : N≤399) (law : Legal (Ground N) F) (over : B N<F.card) :
    GradeOmit.Eligible true N m F := by
  have same : GradePad.endpoints (GradePad.group m) N=(N,N) := by
    have table : [0,1,2,3,4].all (fun g => (List.range' 290 110).all fun n =>
        decide (GradePad.endpoints g n=(n,n)))=true := by decide +kernel
    have key : GradePad.group m ∈ [0,1,2,3,4] := by unfold GradePad.group; split_ifs <;> simp
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table _ key) N
      (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  have start : GradeOmit.baseline true N m=N := by simp [GradeOmit.baseline,GradePad.left,same]
  have fixed : GradeOmit.endpoint true N m=N := by simp [GradeOmit.endpoint,GradePad.right,same]
  exact ⟨fixed,N,by omega,start.le,le_rfl,law,over⟩

/-- Pay for a large last layer using the exact row lengths. -/
theorem exclude (bounds : 290≤a ∧ b≤399 ∧ 9≤m ∧ m≤20)
    (early : Early a b m 6 m) (middle : Terminal a b m) (later : Later a b m)
    (lo : a≤N) (hi : N≤b) (law : Legal (Ground N) F) (over : B N<F.card)
    (cut : Cut N F m c T) : False := by
  obtain ⟨P,hp,len,least⟩ := GradeBelow.shortest (by omega) (by omega) law over cut (by omega)
  have bad := eligible (m:=m) (by omega) (by omega) law over
  have h := origin_bound (show 7≤m by omega)
  obtain ⟨v,lv,vm,frame⟩ := GradeRelay.first (r:=origin m) (by omega) law cut (by omega) (by omega)
  by_cases small : P.card≤frontCap m
  · exact early lo hi law bad cut hp len small least (by omega) vm vm frame
  have top := (least T (actual_sparse_membership.mp cut.omitter).1).trans cut.size.le
  unfold frontCap at small
  have short : 9≤m ∧ m≤20 := by split at small <;> omega
  rw [ite_eq_left short] at small
  have zero {k} (h : k≤P.card) : (before F k).card≤0 := by
    rw [show before F k=∅ from Finset.eq_empty_of_forall_notMem fun S hs =>
      (Finset.mem_filter.mp hs).2.not_ge (h.trans (least S (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1))]
    exact le_rfl
  have start (S) (hs : S∈F) := (show m-1≤P.card by omega).trans (least S hs)
  have pay := middle lo hi law bad cut start
  let tar := GradeOmit.tariff (m:=m) (show N≤720 by omega)
  have width := tar.width
  have flat : 2*m≤GradeOmit.adjusted N m := by omega
  have limit := restriction_at tar flat law cut (by omega)
  have few : (before F m).card≤m := by
    by_contra! many
    by_cases below : (before F m).card≤N
    · exact pay _ (List.mem_cons_of_mem _ List.mem_cons_self)
        ⟨GradeRange.ceilingZ_le limit (by omega) le_rfl many,below,zero (by omega)⟩
    have cost := dense_prefix_at tar flat law cut (m-1) (by omega) (by omega)
      (by rw [Nat.sub_add_cancel (by omega : 1≤m)];omega)
    have base : mass F≤GradeLow.ceiling (GradeOmit.adjusted N m) m (m-1) := by unfold GradeLow.ceiling; omega
    by_cases light : (before F m).card≤GradePacking.threshold N m (m-1) 4
    · exact pay _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        ⟨base,light,zero (by omega)⟩
    have extra := GradeCrowd.dense_at (v:=m-1) tar law cut (by omega)
      (by omega) (by omega) start (by rw [Nat.sub_add_cancel (by omega : 1≤m)];omega)
    exact pay _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      ⟨le_min base extra,GradeWeight.rooted law cut (Finset.Subset.refl _),zero (by omega)⟩
  let H := (CrookedMembers F).filter fun S => S.card=m
  rcases dichotomy (by omega) (by omega) law cut
    (A:=H) (Finset.filter_subset _ _) (fun _ h => (Finset.mem_filter.mp h).2) with cheap|quota
  · exact pay _ List.mem_cons_self
      ⟨cheap,few,zero (by omega)⟩
  have num : (before F (m+1)).card≤(before F m).card+smallLayer m N := by
    refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le (before F m) H).trans
      (Nat.add_le_add_left quota _))
    intro S hs
    obtain ⟨i,j⟩ := Finset.mem_filter.mp hs
    simp only [before,H,Finset.mem_union,Finset.mem_filter,i,true_and]
    omega
  have basic : mass F≤PrefixCost.ordinary (GradeOmit.adjusted N m) m P.card :=
    tar.simple law cut hp (by omega) le_rfl top
  by_cases eq : P.card=m
  · rw [eq] at basic
    have bill := later.last lo hi law bad cut (fun S hs => eq.ge.trans (least S hs))
    have none := zero eq.ge
    by_cases low : (before F (m+1)).card≤m*m
    · exact bill _ (List.mem_cons_of_mem _ List.mem_cons_self) ⟨basic,low,none⟩
    have bound := limit m le_rfl (by simpa using Nat.lt_of_not_ge low)
    exact bill _ List.mem_cons_self
      ⟨by change mass F≤ceilingZ (GradeOmit.adjusted N m) m m; unfold ceilingZ; omega,by change _≤smallLayer m N; omega,none⟩
  rw [show P.card=m-1 by omega] at basic
  exact later.penult lo hi law bad cut start _ List.mem_cons_self
    ⟨basic,num.trans (Nat.add_le_add_right few _),few⟩

end JSP233.GradeArcs
