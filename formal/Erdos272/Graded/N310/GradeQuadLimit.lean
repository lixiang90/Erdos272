module

public import Erdos272.Graded.N310.GradeQuadLate
import all Erdos272.Graded.N400.GradeTier
import all Erdos272.Graded.N400.GradeWeight
import all Erdos272.Graded.N400.GradeRelay

@[expose] public section
namespace JSP233.GradeQuad
open StarCompletion GradeMass GradeWindow GradeBlock GradePivot
open GradeTier (Early origin_bound origin frontCap)
open FirstSparseCut20258 PrivatePairExistence Density41 SparseSmall39
open GradeTern
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {a b N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

def prices (m n : ℕ) : List GradeTern.Caps :=
  [⟨GradeFour.ceiling n m,GradeTern.ceiling n m,m,0⟩,
   ⟨GradeFour.height n m (m-1),height n m (m-1),n,0⟩,
   ⟨GradeLow.ceiling (GradeOmit.adjusted n m) m (m-1),height n m (m-1),GradePacking.threshold n m (m-1) 4,0⟩,
   ⟨GradeFour.top n m (m-1),GradeTern.top n m (m-1),DegreeBudget n m,0⟩]

abbrev Terminal (a b m : ℕ) := Band a b (m-1) (m-1) m (prices m)

/-- Pay for a large last layer using the exact row lengths. -/
theorem exclude (bounds : 290≤a ∧ b≤317 ∧ 9≤m ∧ m≤15)
    (early : Early a b m 6 m) (middle : Terminal a b m) (later : Later a b m)
    (lo : a≤N) (hi : N≤b) (law : Legal (Ground N) F) (over : B N<F.card)
    (cut : Cut N F m c T) : False := by
  obtain ⟨P,hp,len,least⟩ := GradeBelow.shortest (by omega) (by omega) law over cut (by omega)
  have bad := GradeArcs.eligible (m:=m) (by omega) (by omega) law over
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
  have few : (before F m).card≤m := by
    by_contra! many
    by_cases below : (before F m).card≤N
    · exact pay _ (List.mem_cons_of_mem _ List.mem_cons_self)
        ⟨GradeFour.penultimate (by omega) law cut (by omega) (by omega) many,
         penultimate (by omega) law cut (by omega) (by omega) many,below,zero (by omega)⟩
    by_cases light : (before F m).card≤GradePacking.threshold N m (m-1) 4
    · let tar := GradeOmit.tariff (m:=m) (show N≤720 by omega)
      have width := tar.width
      have cost := dense_prefix_at tar (by omega) law cut (m-1) (by omega) (by omega)
        (by rw [Nat.sub_add_cancel (by omega : 1≤m)];omega)
      exact pay _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        ⟨by refine (GradeFour.le_mass F).trans ?_
            change mass F≤GradeLow.ceiling (GradeOmit.adjusted N m) m (m-1)
            unfold GradeLow.ceiling;omega,
         penultimate (by omega) law cut (by omega) (by omega) many,light,zero (by omega)⟩
    have high : GradePacking.threshold N m (m-1) 4<(before F (m-1+1)).card :=
      by rw [Nat.sub_add_cancel (by omega : 1≤m)];omega
    exact pay _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      ⟨GradeFour.dense (by omega) (by omega) law cut (by omega) (by omega) (by omega)
        (by omega) start high,
       dense (by omega) (by omega) law cut (by omega) (by omega) (by omega)
        (by omega) start high,
       GradeWeight.rooted law cut (Finset.Subset.refl _),zero (by omega)⟩
  let H := (CrookedMembers F).filter fun S => S.card=m
  have quota : H.card≤smallLayer m N := by
    by_contra! big
    have cap := (GradeFour.dichotomy (by omega) (by omega) law cut
      (A:=H) (Finset.filter_subset _ _) (fun _ h => (Finset.mem_filter.mp h).2)).resolve_right big.not_ge
    have cap3 := (dichotomy (by omega) (by omega) law cut
      (A:=H) (Finset.filter_subset _ _) (fun _ h => (Finset.mem_filter.mp h).2)).resolve_right big.not_ge
    exact pay _ List.mem_cons_self ⟨cap,cap3,few,zero (by omega)⟩
  have num : (before F (m+1)).card≤(before F m).card+smallLayer m N := by
    refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le (before F m) H).trans
      (Nat.add_le_add_left quota _))
    intro S hs
    obtain ⟨i,j⟩ := Finset.mem_filter.mp hs
    simp only [before,H,Finset.mem_union,Finset.mem_filter,i,true_and]
    omega
  have basic := GradeFour.plain (by omega) law cut hp (Finset.card_pos.mp (by omega)) le_rfl top (by omega)
  have basic3 := plain (by omega) law cut hp (Finset.card_pos.mp (by omega)) le_rfl top (by omega)
  by_cases eq : P.card=m
  · rw [eq] at basic basic3
    have bill := later.last lo hi law bad cut (fun S hs => eq.ge.trans (least S hs))
    have none := zero eq.ge
    by_cases low : (before F (m+1)).card≤m*m
    · exact bill _ (List.mem_cons_of_mem _ List.mem_cons_self) ⟨basic,basic3,low,none⟩
    exact bill _ List.mem_cons_self
      ⟨GradeFour.crowded (by omega) law cut (by omega) (by omega) (by omega),
       crowded (by omega) law cut (by omega) (by omega) (by omega),
       by change _≤smallLayer m N; omega,none⟩
  rw [show P.card=m-1 by omega] at basic basic3
  exact later.penult lo hi law bad cut start _ List.mem_cons_self
    ⟨basic,basic3,num.trans (Nat.add_le_add_right few _),few⟩

end JSP233.GradeQuad
