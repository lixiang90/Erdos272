module

public import Erdos272.Graded.N365.GradeCredit
public import Erdos272.Graded.N365.GradeBelowRoot
import all Erdos272.Graded.N365.GradeCredit

@[expose] public section
namespace JSP233.GradeRing
open StarCompletion SourceBridge208 IntrinsicTriples208 ActualCorePairs200000
open GradeOrbit (line marked mark Close away off remote remote_bound budget population)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

variable {n l : ℕ} {S : Finset ℤ}

/-- The one-point price of a core with at least l-1 sites. -/
def price (l : ℕ) := (l-1).choose 2-(l-1)/2

private theorem table : ∀ l∈Finset.Icc 18 36,
    price l≤UniformNumeric84364.value 48 ∧
    price l≤SourceWindow.tailFloor l (l-8) ∧
    (∀ i∈Finset.Icc 2 8,price l≤GradeMinor.value (l-i) i) ∧
    ∀ a∈Finset.Ico (l-1) 47,price l≤off a 1 ∧ price l≤remote a (l-1) := by decide +kernel

/-- A large source failing the one-point price must lie on one
lattice and have an exterior site within l-1 steps of the core. -/
theorem outside (lo : 18≤l) (hi : l≤36) (small : n≤399)
    (inside : S⊆Ground n) (bad : ¬IsAP S) (sz : l≤S.card)
    (poor : (Pool S).card<price l) : marked (l-1) S := by
  obtain ⟨wide,narrow,many,single⟩ := table l (Finset.mem_Icc.mpr ⟨lo,hi⟩)
  have top : S.card<48 := by
    by_contra! h
    exact poor.not_ge (UniformCardPool20258.pool_floor (by omega : n≤2^18)
      inside bad (by decide : 4≤48) (by decide) h wide)
  have pos := MixedCore200000.crooked_defect_positive (by omega : 2≤S.card) bad
  have bound := maxAPSize_le_card S
  have low : l-8<MaxAPSize S := by
    by_contra! h
    exact poor.not_ge (narrow.trans (SourceWindow.tail_le (by omega) sz (by omega) h))
  have one : Defect S=1 := by
    by_contra ne
    let i := max 2 (l-MaxAPSize S)
    have right := many i (Finset.mem_Icc.mpr (by unfold i;omega))
    exact poor.not_ge (right.trans (GradeMinor.intrinsic (by omega) inside bad
      (by omega) (by omega) (by unfold i;omega) (by unfold i Defect;unfold Defect at pos ne;omega)))
  have range : MaxAPSize S∈Finset.Ico (l-1) 47 := Finset.mem_Ico.mpr
    (by unfold Defect at one;omega)
  obtain ⟨a,b⟩ := single _ range
  obtain ⟨P,d,p,_,sub,size,hp,atP,_⟩ := actual_source_core (by omega : 2≤S.card)
  have aligned : S⊆line S d p := by
    by_contra h
    rw [←one] at a
    exact poor.not_ge (a.trans (away (by omega) inside (by omega) (by omega)
      (by omega) hp atP size h))
  apply mark hp atP aligned ((Finset.mem_Ico.mp range).1.trans size.ge)
  by_contra far
  have source := remote_bound hp atP aligned far
  rw [Finset.card_sdiff_of_subset sub,size,
    show S.card-MaxAPSize S=1 from one,one_mul] at source
  exact poor.not_ge (b.trans source)

/-- Sum the high price, discounting only the marked sources. -/
theorem total {A : Finset (Finset ℤ)} {h : ℕ} (lo : 18≤l) (hi : l≤36)
    (small : n≤399) (law : Legal (Ground n) A) (bad : ∀ S∈A,¬IsAP S)
    (sz : ∀ S∈A,l≤S.card) (le : h≤price l) :
    h*A.card≤(∑ S∈A,(Pool S).card)+budget n (l-1)*(h-UniformNumeric84364.value l) := by
  let D := A.filter (marked (l-1))
  have inc : D⊆A := Finset.filter_subset _ _
  have num : D.card≤budget n (l-1) :=
    population ⟨fun S h => law.1 S (inc h),fun S h T k => law.2 S (inc h) T (inc k)⟩
      (fun _ h => (Finset.mem_filter.mp h).2)
  have each (S) (hs : S∈A) :
      h≤(Pool S).card+(if marked (l-1) S then h-UniformNumeric84364.value l else 0) := by
    split
    · have := UniformCardPool20258.pool_floor (by omega : n≤2^18) (law.1 S hs)
        (bad S hs) (by omega : 4≤l) (by omega) (sz S hs) (le_refl _)
      omega
    next no =>
      exact le.trans (le_of_not_gt fun h => no (outside lo hi small (law.1 S hs) (bad S hs) (sz S hs) h))
  have sum := Finset.sum_le_sum each
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm A.card,Finset.sum_add_distrib,←Finset.sum_filter,
    Finset.sum_const,smul_eq_mul] at sum
  exact sum.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ num) _)

end JSP233.GradeRing
