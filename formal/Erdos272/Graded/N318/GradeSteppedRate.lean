module

public import Erdos272.Graded.N339.GradeStretchPrice
import all Erdos272.Graded.N339.GradeRing

@[expose] public section
namespace JSP233.GradeTariff
open GradeRing (price)
open StarCompletion SourceBridge208 IntrinsicTriples208 ActualCorePairs200000
open GradeOrbit (line endMark select_end Close away off remote remote_bound limit packed)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {n l E h : ℕ} {S : Finset ℤ}

private theorem table : ∀ l∈Finset.Icc 26 44,
    price l≤UniformNumeric84364.value 60 ∧
    price l≤SourceWindow.tailFloor l (l-12) ∧
    (∀ i∈Finset.Icc 2 12,price l≤GradeMinor.value (l-i) i) ∧
    ∀ a∈Finset.Ico (l-1) 59,price l≤off a 1 := by decide +kernel

def rate (l E h : ℕ) : Prop := E≤l-1 ∧ h≤price l ∧
  ∀ a∈Finset.Ico (l-1) 59,h≤remote a E

instance (l E h : ℕ) : Decidable (rate l E h) := by unfold rate;infer_instance

/-- The smaller cutoff E needs only the corresponding price for
a single far exterior point. The other bounds remain unchanged. -/
theorem near (lo : 26≤l) (hi : l≤44) (small : n≤399)
    (inside : S⊆Ground n) (bad : ¬IsAP S) (sz : l≤S.card)
    (test : rate l E h) (few : (Pool S).card<h) : endMark l E S := by
  obtain ⟨el,high,fee⟩ := test
  have poor := few.trans_le high
  obtain ⟨wide,narrow,many,single⟩ := table l (Finset.mem_Icc.mpr ⟨lo,hi⟩)
  have top : S.card<60 := by
    by_contra! h
    exact poor.not_ge (UniformCardPool20258.pool_floor (by omega : n≤2^18)
      inside bad (by decide : 4≤60) (by decide) h wide)
  have pos := MixedCore200000.crooked_defect_positive (by omega : 2≤S.card) bad
  have bound := maxAPSize_le_card S
  have low : l-12<MaxAPSize S := by
    by_contra! h
    exact poor.not_ge (narrow.trans (SourceWindow.tail_le (by omega) sz (by omega) h))
  have one : Defect S=1 := by
    by_contra ne
    let i := max 2 (l-MaxAPSize S)
    have right := many i (Finset.mem_Icc.mpr (by unfold i;omega))
    exact poor.not_ge (right.trans (GradeMinor.intrinsic (by omega) inside bad
      (by omega) (by omega) (by unfold i;omega) (by unfold i Defect;unfold Defect at pos ne;omega)))
  have range : MaxAPSize S∈Finset.Ico (l-1) 59 := Finset.mem_Ico.mpr
    (by unfold Defect at one;omega)
  have a := single _ range
  obtain ⟨P,d,p,_,sub,size,hp,atP,_⟩ := actual_source_core (by omega : 2≤S.card)
  have aligned : S⊆line S d p := by
    by_contra h
    rw [←one] at a
    exact poor.not_ge (a.trans (away (by omega) inside (by omega) (by omega)
      (by omega) hp atP size h))
  have eq : (S\P).card=1 := by rw [Finset.card_sdiff_of_subset sub,size];exact one
  refine select_end hp atP aligned eq (by have := (Finset.mem_Ico.mp range).1;omega)
    (by have := (Finset.mem_Ico.mp range).1;omega) ?_
  by_contra far
  have source := remote_bound hp atP aligned far
  rw [eq,one_mul,size] at source
  exact few.not_ge ((fee _ range).trans source)

end JSP233.GradeTariff
