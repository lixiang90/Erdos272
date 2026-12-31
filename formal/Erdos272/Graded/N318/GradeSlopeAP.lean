module

public import Erdos272.Graded.N318.GradeSlopeCap
import all Erdos272.Graded.N400.GradeCross

@[expose] public section
namespace JSP233.GradeSlope
open StarCompletion GradeBelow APGeometry APCount41 GradeEscape
open GradeRange (chunk)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {N c L R m : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ} {x : ℤ}

open PrivatePairExistence GradeTrace GradeCross APClassFrame88404
open APClasses88404 ProgressionPartition20258 StrideQuotients20258
open OneSided47 Straddling47 ResidueRoot47 DenseDeletion40 CrossGap20258
open RootedIntervals46 NonIntervalAP47

def adjusted (n : ℕ) := flat n+compactTail (n-1) 3 40 {1}-compactTail (n-1) 1 40 {1}

private def check (n : ℕ) :=
  let a := 4*((n+2)/3)
  budgetFits n (adjusted n+a) (40*(n+10)/11-a) &&
    decide (7*n^2+16*(3*n+1+flat n)≤16*B n)

theorem parity_at (lo : 290≤N) (hi : N≤338) :
    7*N^2+16*(3*N+1+flat N)≤16*B N ∧
    ∀ s k : ℕ,3≤k → k≤11 → k*(s-1)≤N-1 →
      budgetFits N (adjusted N+4*s) (s*(k-2).choose 2)=true := by
  have ok : (List.range' 290 49).all check=true := by
    iterate 8 (apply chunk 6; · as_aux_lemma => decide +kernel)
    decide +kernel
  have h := List.all_eq_true.mp ok N (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp h
  refine ⟨of_decide_eq_true v,?_⟩
  intro s k hk le span
  have small : s≤(N+2)/3 := by
    have := (Nat.mul_le_mul_right (s-1) hk).trans span
    omega
  have both : 4*s+s*(k-2).choose 2≤40*(N+10)/11 := by
    have e : 11*(4+(k-2).choose 2)≤40*k := by interval_cases k <;> decide
    have num : k*s≤N+10 := by rw [Nat.mul_sub,Nat.mul_one] at span; omega
    apply (Nat.le_div_iff_mul_le (by decide : 0<11)).mpr
    calc
      _ = s*(11*(4+(k-2).choose 2)) := by ring
      _ ≤ s*(40*k) := Nat.mul_le_mul_left _ e
      _ = 40*(k*s) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ num
  unfold budgetFits at u ⊢
  obtain ⟨p,q,r⟩ := of_decide_eq_true u
  exact decide_eq_true (by dsimp only at *;omega)

/-- Removing progressions of sizes two and three loses at most four
choices per point of a transversal. Keep the unit class separately. -/
theorem AP_cap {G : Finset (Finset ℤ)} (lo : 290≤N) (law : Legal (Ground N) G)
    (small : ∀ S∈G,S.card≤3 → x∈S) (mem : P∈G) (out : x∉P) :
    (G.filter IsAP).card ≤ 1+(StepAP G 1).card+compactTail (N-1) 3 40 {1}+4*P.card := by
  let A := (G.filter IsAP).filter fun S => S.card≤3
  let H := G\A
  have inc : A⊆G := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have cut : A.card≤P.card*(∑ i∈Finset.range (3+1),i.choose 2) := by
    apply GradeWindow.short_lines out
    intro S hs
    obtain ⟨ap,sz⟩ := Finset.mem_filter.mp hs
    have key := small S (inc hs) sz
    exact ⟨(Finset.mem_filter.mp ap).2,key,sz,isAP_nonempty (law.2 S (inc hs) P mem
      (by rintro rfl; exact out key))⟩
  rw [show (∑ i∈Finset.range (3+1),i.choose 2)=4 by decide] at cut
  have sub : H⊆G := Finset.sdiff_subset
  have legal : Legal (Ground N) H :=
    ⟨fun S hs => law.1 S (sub hs),fun S hs U hu => law.2 S (sub hs) U (sub hu)⟩
  have long (i) (S) (hs : S∈StepAP H i) : 3<S.card := by
    have keep := APClasses88404.subset H i hs
    exact lt_of_not_ge fun sz => (Finset.mem_sdiff.mp keep).2
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨sub keep,is_ap hs⟩,sz⟩)
  have kept : ({1} : Finset ℕ)⊆Finset.Icc 1 (N-1) := Finset.singleton_subset_iff.mpr
    (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)
  have aps := actual_AP_partition (k:=3) (by omega) legal _ kept (fun i _ => long i)
  rw [←compact_tail_eq (a:=40) (by omega) kept,Finset.sum_singleton] at aps
  have cover : G.filter IsAP⊆A∪H.filter IsAP := by
    intro S hs
    by_cases e : S∈A
    · exact Finset.mem_union_left _ e
    obtain ⟨m,ap⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨m,e⟩,ap⟩)
  have cards := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  have le := Finset.card_le_card (show StepAP H 1⊆StepAP G 1 from Finset.filter_subset_filter _ sub)
  omega

end JSP233.GradeSlope
