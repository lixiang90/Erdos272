module

public import Erdos272.Retention.N1050.CrowdedFee
public import Erdos272.Counting.N712.GapCoreMoment
public import Erdos272.Retention.N704.OutsideRoot
public import Erdos272.Retention.N850.ChainSeven
public import Erdos272.Counting.N20258.ProgressionTail20258
public import Erdos272.Arithmetic.N2100.ExclusiveSquare

@[expose] public section
namespace JSP233.OutsideMoment
open FocalExterior (Spec extra head)
open StarCompletion APGeometry APCount41 HarmonicAbel29 DenseDeletion40
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

open GapCoreMoment (HighSteps)
open APClasses88404 ProgressionLengths20258

private theorem tails {a m t N : ℕ} {Y : Finset (Finset ℤ)}
    (hi : N<707) (ht : 1≤t) (legal : Legal (Ground N) Y)
    (step : ∀ S∈Y,IsAP S ∧ Step S∈Finset.Ioc a m)
    (large : ∀ S∈Y,t<S.card) :
    Y.card≤∑ d∈Finset.Ioc a m,tail (705/d) t := by
  have map : Set.MapsTo Step Y (Finset.Ioc a m) := fun S h => (step S h).2
  rw [Finset.card_eq_sum_card_fiberwise map]
  have enlarged : Legal (Ground 706) Y := by
    refine ⟨?_,legal.2⟩
    intro S hs z hz
    have := (mem_ground N _).mp (legal.1 S hs hz)
    exact (mem_ground 706 _).mpr (by omega)
  apply Finset.sum_le_sum
  intro d hd
  have pos := (Finset.mem_Ioc.mp hd).1
  have inc : Y.filter (fun S => Step S=d)⊆StepAP Y d := by
    intro S hs
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨h,(step S h).1,by have := large S h;omega,e⟩
  exact (Finset.card_le_card inc).trans (ProgressionTail20258.actual_step_tail
    (by decide : 1≤706) (by omega : 0<d) enlarged (fun S hs => large S (subset Y d hs)))


theorem high_bound {N c L R m t : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 704≤N) (hi : N<707) (g : RootModel291012.Start N c L R F P T)
    (ht : 1≤t) (large : ∀ S∈F,(c:ℤ)∉S → t<S.card) :
    (HighSteps F c m).card≤∑ d∈Finset.Ioc m 11,tail (705/d) t := by
  have mem (S : Finset ℤ) (hs : S∈HighSteps F c m) : S∈F ∧ IsAP S ∧ (c:ℤ)∉S := by
    obtain ⟨h,miss⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hs).1
    exact ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2,miss⟩
  apply tails hi ht
  · exact ⟨fun S h => g.legal.1 S (mem S h).1,
      fun S hs U hu => g.legal.2 S (mem S hs).1 U (mem U hu).1⟩
  · intro S hs
    obtain ⟨u,v,w⟩ := mem S hs
    exact ⟨v,Finset.mem_Ioc.mpr ⟨lt_of_not_ge (Finset.mem_filter.mp hs).2,
      OutsideRoot.actual_step_le_eleven lo hi g.legal g.near_card g.root u v w⟩⟩
  · exact fun S hs => large S (mem S hs).1 (mem S hs).2.2

#print axioms high_bound
end
end JSP233.OutsideMoment
