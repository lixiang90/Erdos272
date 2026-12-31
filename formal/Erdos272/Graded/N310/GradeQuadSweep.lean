module

public import Erdos272.Graded.N318.GradeTwinWidths
public import Erdos272.Graded.N310.GradeFourthForce
public import Erdos272.Graded.N310.GradeFourthHeight
import all Erdos272.Graded.N365.GradeBelowDual

@[expose] public section
namespace JSP233.GradeQuad
open AnchorCompletion38 SourceBridge208 GradePacking GradeFork
open StarCompletion GradeWindow GradeMass GradeCharge GradeRelay
open FirstSparseCut20258 PrivatePairExistence Density41 SparseSmall39
open GradeSweep (D)
open GradeTern (three)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {N m v b : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T P : Finset ℤ}

open GradeTwin (boxes)

/-- Use a member through the root when available. If the shortest
member misses the root it shortens the population estimate as well. -/
theorem bounds (hi : N≤317) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (hp : P∈F) (pos : 2≤P.card) (small : P.card≤b) (vm : v<m) (miss : Miss F c v) :
    ∃ i : Bool, (i=true → b<v) ∧
      GradeFour.four F≤boxes (GradeFour.cost N) m b v i ∧
      three F≤boxes (GradeTern.cost N) m b v i ∧
      (before F m).card≤D N (if i then b else m) := by
  have sparse := cut.sparse
  have inc : before F m⊆RootPart (CrookedMembers F) c := by
    intro S h
    obtain ⟨a,b⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨a,?_⟩
    obtain ⟨p,q⟩ := Finset.mem_filter.mp a
    by_contra out
    exact b.not_ge (cut.minimum S (actual_sparse_membership.mpr ⟨p,q,by omega⟩) out)
  have bound {V : Finset ℤ} {s : ℕ} (mem : V∈F) (out : c∉V) (size : V.card≤s) (sm : s≤m) :
      (before F m).card≤D N s := by
    have d := degreeBudget_closed N s (by omega) (by omega)
    rw [Nat.choose_two_right] at d
    unfold D
    exact ((Finset.card_le_card inc).trans (MixedOmitter20258.actual_degree law mem out)).trans
      ((degreeBudget_mono N size).trans (by omega))
  have good (S) (hs : S∈F) (cs : c∈S) := meets_of_mem law hs ⟨c,cs⟩
  have hit := meets_of_mem law hp (Finset.card_pos.mp (by omega))
  by_cases special : b<v ∧ c∉P
  · refine ⟨true,fun _ => special.1,?_,?_,bound (s:=b) hp special.2 small (by omega)⟩
    · apply GradeFour.table (by omega) law (Finset.Subset.refl F) (law.1 _ hp) hit small (by omega)
      intro z hz
      obtain ⟨V,h,cv,out,sz⟩ := miss z (fun e => special.2 (e ▸ hz))
      exact ⟨V,law.1 _ h,out,sz,good V h cv⟩
    apply GradeTern.table (by omega) law (Finset.Subset.refl F) (law.1 _ hp) hit small (by omega)
    intro z hz
    obtain ⟨V,h,cv,out,sz⟩ := miss z (fun e => special.2 (e ▸ hz))
    exact ⟨V,law.1 _ h,out,sz,good V h cv⟩
  obtain ⟨U,hu,key,sz⟩ : ∃ U∈F,c∈U ∧ U.card≤min b v := by
    by_cases h : b<v
    · exact ⟨P,hp,of_not_not (fun e => special ⟨h,e⟩),by omega⟩
    obtain ⟨U,hu,x,_,su⟩ := miss (c+1) (by omega)
    exact ⟨U,hu,x,by omega⟩
  have ht := (actual_sparse_membership.mp cut.omitter).1
  refine ⟨false,by simp,?_,?_,bound ht cut.misses cut.size.le le_rfl⟩
  all_goals
    let A := Avoiders F c
    have sub : A⊆F := Finset.filter_subset _ _
    have er (V) (h : V∈F) (cv : c∈V) : meets A (V.erase c) := by
      intro S s
      obtain ⟨z,hz⟩ := good V h cv S (sub s)
      obtain ⟨i,j⟩ := Finset.mem_inter.mp hz
      exact ⟨z,Finset.mem_inter.mpr ⟨i,Finset.mem_erase.mpr
        ⟨by rintro rfl; exact (Finset.mem_filter.mp s).2 i,j⟩⟩⟩
    have other (z) (hz : z∈U.erase c) : ∃ V⊆Ground N,z∉V ∧ V.card≤v-1 ∧ meets A V := by
      obtain ⟨V,h,cv,out,sz⟩ := miss z (Finset.mem_erase.mp hz).1
      exact ⟨_,(Finset.erase_subset ..).trans (law.1 _ h),fun a => out (Finset.mem_erase.mp a).2,
        by rw [Finset.card_erase_of_mem cv]; omega,er V h cv⟩
  · have away := GradeFour.table (p:=min b v-1) (by omega) law sub ((Finset.erase_subset ..).trans (law.1 _ hu))
      (er U hu key) (by rw [Finset.card_erase_of_mem key]; omega) (by omega) other
    let f := fun S => min 4 (Defect S)
    have paid := GradeFourth.second law (Finset.filter_subset (fun S => c∈S) F)
      (by omega) (law.1 _ ht) cut.misses cut.size.le (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ h => meets_of_mem law ht (Finset.card_pos.mp (by rw [cut.size]; omega)) _
        (Finset.mem_filter.mp h).1) (Finset.empty_subset _) (fun _ _ => by simp)
    change (∑ S∈F,f S)≤GradeFour.cost N 1 m+GradeFour.cost N (min b v-1) (v-1)
    rw [←Finset.sum_filter_add_sum_filter_not F (fun S => c∈S) f]
    exact Nat.add_le_add (by simpa [GradeFour.cost,f] using paid) away
  · have away := GradeTern.table (p:=min b v-1) (by omega) law sub ((Finset.erase_subset ..).trans (law.1 _ hu))
      (er U hu key) (by rw [Finset.card_erase_of_mem key]; omega) (by omega) other
    let f := fun S => min 3 (Defect S)
    have paid := GradeThird.second law (Finset.filter_subset (fun S => c∈S) F)
      (by omega) (law.1 _ ht) cut.misses cut.size.le (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ h => meets_of_mem law ht (Finset.card_pos.mp (by rw [cut.size]; omega)) _
        (Finset.mem_filter.mp h).1) (Finset.empty_subset _) (fun _ _ => by simp)
    change (∑ S∈F,f S)≤GradeTern.cost N 1 m+GradeTern.cost N (min b v-1) (v-1)
    rw [←Finset.sum_filter_add_sum_filter_not F (fun S => c∈S) f]
    exact Nat.add_le_add (by simpa [GradeTern.cost,f] using paid) away

end JSP233.GradeQuad
