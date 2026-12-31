module

public import Erdos272.Graded.N400.GradeDense
import all Erdos272.Graded.N400.GradeDense
public import Erdos272.Graded.N365.GradeBelowRoot

@[expose] public section
namespace JSP233.GradeRing
open StarCompletion SourceBridge208 GradeDense GradeBelow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Once every avoider has size strictly above 52.5 percent,
at most N crooked members can miss the root. -/
theorem dense {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 290≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (large : ∀ S∈F,c∉S → 525*N≤1000*S.card) : (omitted F c).card<N+1 := by
  let E := omitted F c
  have sub : E⊆F := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have bad (S) (hs : S∈E) : ¬IsAP S := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
  have lawE : Legal (Ground N) E := ⟨fun S hs => law.1 S (sub hs),
    fun S hs T ht => law.2 S (sub hs) T (sub ht)⟩
  let k := (201*N+399)/400
  have lower (S) (hs : S∈E) := large S (sub hs) (Finset.mem_filter.mp hs).2
  let J := E.filter fun S => k≤MaxAPSize S
  have incl : J⊆E := Finset.filter_subset _ _
  have part : J.card+(E.filter fun S => ¬k≤MaxAPSize S).card = E.card :=
    Finset.card_filter_add_card_filter_not (s:=E) _
  have few := flexible (q:=290) (l:=19/100) (t:=525/1000) (p:=24/100)
    (x:=39/100) (v:=43/100) (by omega) (by omega) (by exact_mod_cast lo) (by norm_num)
    lawE (fun S hs => by
      linarith only [show 525*(N:ℝ)≤1000*S.card by exact_mod_cast lower S hs])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have bound : 100*(E.filter fun S => ¬k≤MaxAPSize S).card≤43*N+200 := by
    exact_mod_cast (show (100:ℝ)*(E.filter fun S => ¬k≤MaxAPSize S).card≤43*N+200 by
      unfold k;linarith only [few])
  have core (S) (hs : S∈J) :
      (N:ℤ)/2∈S ∧ (N:ℤ)/2+1∈S := by
    have := (Finset.mem_filter.mp hs).2
    exact middle (by omega) (lawE.1 S (incl hs)) (by unfold k at this;omega)
  change E.card<N+1
  by_cases h : J.Nonempty
  · obtain ⟨S,hs⟩ := h
    have bound := exterior (J:=J) (Ω:=Ground N) (u:=(N:ℤ)/2)
      ⟨fun S hs => lawE.1 S (incl hs),fun S hs T ht => lawE.2 S (incl hs) T (incl ht)⟩
      (fun S hs => bad S (incl hs)) core hs
    rw [ground_card] at bound
    have := lower S (incl hs)
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty] at part
  omega

end JSP233.GradeRing
