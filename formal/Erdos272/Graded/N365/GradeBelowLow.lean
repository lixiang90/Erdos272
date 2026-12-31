module

public import Erdos272.Graded.N365.GradeBelowPrice
import all Erdos272.Graded.N400.GradeWeight

@[expose] public section
namespace JSP233.GradeBelow
open StarCompletion PrivatePairExistence SparseSmall39 Density41
open GradeWindow GradeMass FirstSparseCut20258
open GradeRange (chunk)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32000

def layer (n m l s w u : ℕ) :=
  enough n m l w (2*w+UniformNumeric84364.value s) (s-1) u 0

instance (n m l s w u : ℕ) : Decidable (layer n m l s w u) := by unfold layer; infer_instance

def middle (n m : ℕ) :=
  max (simpleCost n m (m-1)+m) (denseCost n m (m-1)+DegreeBudget n m)

def pass (n m a b d e : ℕ) : Prop :=
  enough n m m a (2*a+1) 5 (simpleCost n m (m-2)+DegreeBudget n m) (20*m) ∧
  layer n m m (m-1) b (middle n m) ∧ layer n m m m d (denseCost n m m) ∧
  layer n m (m+1) m e (simpleCost n m m+m*m)

instance (n m a b d e : ℕ) : Decidable (pass n m a b d e) := by unfold pass; infer_instance

variable {N m a b d e : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

/-- Split only at the last two possible minimum lengths. A sparse
last layer can be paid for at the next one-mark threshold. -/
theorem stop (lo : 290≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F m c T) (big : 7≤m) (ok : pass N m a b d e) : False := by
  obtain ⟨early,mid,high,last⟩ := ok
  obtain ⟨P,hp,two,small,least⟩ := GradeWeight.minimum law bad cut
  have top := cut.sparse
  have ne := Finset.card_pos.mp (show 0<P.card by omega)
  have root : (before F m).card≤DegreeBudget N m :=
    GradeWeight.rooted law cut (Finset.Subset.refl _)
  by_cases short : P.card≤m-2
  · apply (initial_price lo hi law bad cut (fun S hs => two.trans (least S hs)) big early).not_ge
    exact Nat.add_le_add (simple hi law cut hp ne short (Nat.sub_le ..)) root
  by_cases under : P.card≤m-1
  · have need := recent (s:=m-1) lo hi law bad cut
      (fun S hs => by have := least S hs; omega) (by omega) (by omega) big mid
    apply need.not_ge
    rcases le_or_gt (before F m).card m with few|many
    · exact (Nat.add_le_add (simple hi law cut hp ne under (Nat.sub_le ..)) few).trans (le_max_left ..)
    have hit : meets (before F (m-1+1)) {c} := by
      intro S hs
      obtain ⟨mem,sz⟩ := Finset.mem_filter.mp hs
      obtain ⟨hf,cr⟩ := Finset.mem_filter.mp mem
      have forced : c∈S := by
        by_contra miss
        have x := cut.minimum S (actual_sparse_membership.mpr ⟨hf,cr,by omega⟩) miss
        omega
      exact ⟨c,Finset.mem_inter.mpr ⟨forced,by simp⟩⟩
    have cap := crowded_mass hi law cut (by omega) (Nat.sub_le ..) hit
      (by simpa only [Finset.card_singleton,Nat.one_mul,Nat.sub_add_cancel (by omega : 1≤m)] using many)
    exact (Nat.add_le_add cap root).trans (le_max_right ..)
  have full : ∀ S∈F,m≤S.card := fun S hs => by have := least S hs; omega
  rcases le_or_gt (before F (m+1)).card (m*m) with few|many
  · apply (recent lo hi law bad cut full (by omega) (by omega) (by omega : 7≤m+1) last).not_ge
    exact Nat.add_le_add (simple hi law cut hp ne small le_rfl) few
  have hit : meets (before F (m+1)) T := fun _ hs =>
    meets_of_mem law (actual_sparse_membership.mp cut.omitter).1
      (Finset.card_pos.mp (by rw [cut.size]; omega)) _ (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
  have cap := crowded_mass hi law cut (by omega) le_rfl hit (by rwa [cut.size])
  have empty : before F m=∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro S hs
    obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hs
    exact lt.not_ge (full S (Finset.mem_filter.mp mem).1)
  have need := recent lo hi law bad cut full (by omega) (by omega) big high
  rw [empty,Finset.card_empty,Nat.add_zero] at need
  exact need.not_ge cap

theorem cut7 (lo : 290≤N) (hi : N≤309) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 7 c T) : False := by
  have tab : (List.range' 290 20).all (fun n => decide (pass n 7 484 474 460 229))=true := by
    iterate 4 (apply chunk 4; · as_aux_lemma => decide +kernel)
    decide +kernel
  exact stop lo (by omega) law bad cut (by decide)
    (of_decide_eq_true (List.all_eq_true.mp tab N (List.mem_range'_1.mpr ⟨lo,by omega⟩)))

theorem cut8 (lo : 354≤N) (hi : N≤369) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 8 c T) : False := by
  have tab : (List.range' 354 16).all (fun n => decide (pass n 8 294 280 280 229))=true := by
    iterate 3 (apply chunk 4; · as_aux_lemma => decide +kernel)
    decide +kernel
  exact stop (by omega) (by omega) law bad cut (by decide)
    (of_decide_eq_true (List.all_eq_true.mp tab N (List.mem_range'_1.mpr ⟨lo,by omega⟩)))

end JSP233.GradeBelow
