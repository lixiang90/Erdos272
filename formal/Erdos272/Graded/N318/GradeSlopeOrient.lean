module

public import Erdos272.Graded.N318.GradeSlopeAP
public import Erdos272.Graded.N318.GradeSlopeMany
import all Erdos272.Graded.N365.GradeBelowFrame
import all Erdos272.Graded.N400.GradeCross

@[expose] public section
namespace JSP233.GradeSlope
open StarCompletion GradeBelow APGeometry APCount41 GradeEscape
open GradeRange (chunk)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {N : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ} {c : ℤ}

open PrivatePairExistence GradeTrace GradeCross
open APClasses88404 ProgressionPartition20258 StrideQuotients20258
open OneSided47 Straddling47 ResidueRoot47 DenseDeletion40 CrossGap20258
open RootedIntervals46 NonIntervalAP47 GradeEnvelope FamilyReflect43 RootModel291012

theorem facing (lo : 290≤N) (hi : N≤338) (hc : c∈Ground N) (law : Legal (Ground N) F)
    (bad : B N<F.card) (root : Shared F c (topSize N)) : Facing N F c := by
  have few := GradeSlope.few lo hi hc law bad root
  have existsAP := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0<2) (many lo hi hc law bad root))
  obtain ⟨parity,check⟩ := parity_at lo hi
  let E := (CrookedMembers F).filter fun S => c∉S
  let G := F\E
  let J := escapes F c
  have inc : G⊆F := Finset.sdiff_subset
  have leg : Legal (Ground N) G := ⟨fun S hs => law.1 S (inc hs),
    fun S hs U hu => law.2 S (inc hs) U (inc hu)⟩
  have through (S) (hs : S∈G) (crook : ¬IsAP S) : c∈S := by
    by_contra no
    exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨inc hs,crook⟩,no⟩)
  have eq (P) : P∈J ↔ P∈G ∧ c∉P := by
    constructor
    · intro h
      obtain ⟨m,a⟩ := Finset.mem_filter.mp h
      obtain ⟨p,q⟩ := Finset.mem_filter.mp m
      exact ⟨Finset.mem_sdiff.mpr ⟨p,fun e =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp e).1).2 a⟩,q⟩
    rintro ⟨h,out⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨inc h,out⟩,
      Classical.byContradiction (fun no => out (through P h no))⟩
  have part : G.card+E.card=F.card := Finset.card_sdiff_add_card_eq_card
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  change E.card<_ at few
  have forced (P) (hp : P∈J) (cross : StraddlesRoot c P) (k : ℕ) (hk : 3≤k)
      (b) (ap : APAt (k:ℤ) b P) : reserve N<(StepAP J 1).card := by
    obtain ⟨p,out⟩ := (eq P).mp hp
    have span := GradeCross.step_bound hc (leg.1 P p) cross ap
    have size := initial lo hi law bad root P (inc p) out
    unfold base at size
    have up : k≤11 := by
      by_contra! big
      have := (Nat.mul_le_mul_right (P.card-1) big).trans span
      omega
    have budget := GradeCross.total lo (check _ _ hk up span) hc leg through p out cross hk ap le_rfl
    have aps := AP_cap lo leg (fun S hs sz =>
      small_root lo (by omega) law bad root S (inc hs) (by omega)) p out
    unfold adjusted at budget
    have cover : StepAP G 1⊆RootedIntervals G c ∪ StepAP J 1 := by
      intro S hs
      obtain ⟨m,u⟩ := Finset.mem_filter.mp hs
      by_cases h : c∈S
      · obtain ⟨p,ap1⟩ := ap_at hs
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,h,actual_step_one_interval ap1⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(eq S).mpr ⟨m,h⟩,u⟩)
    have cards := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
    have all : (G.filter IsAP).card+(CrookedMembers G).card=G.card :=
      Finset.card_filter_add_card_filter_not _
    omega
  refine ⟨?_,forced⟩
  by_contra none
  have cross := actual_no_one_sided_cross (F:=G) (c:=c) (by
    rintro ⟨P,hp,out,side⟩
    exact none ⟨P,(eq P).mpr ⟨hp,out⟩,side⟩)
  have no : ¬LargeStepAvoider G c := by
    rintro ⟨P,hp,out,k,hk,b,ap⟩
    have pos := forced P ((eq P).mpr ⟨hp,out⟩) (cross P hp out) k hk b ap
    obtain ⟨S,hs⟩ := Finset.card_pos.mp (show 0<(StepAP J 1).card by omega)
    obtain ⟨mem,miss⟩ := (eq S).mp (APClasses88404.subset _ _ hs)
    obtain ⟨a,h⟩ := ap_at hs
    exact miss (actual_interval_straddled_root (actual_step_one_interval h) (cross S mem miss))
  obtain ⟨P,hit⟩ := existsAP
  have cost := GradeResidue.parity leg through cross no ⟨P,(eq P).mp hit⟩
  omega

structure Oriented (N c L R : ℕ) (F : Finset (Finset ℤ)) (P T : Finset ℤ) : Prop where
  start : Start N c L R F P T
  root : Shared F c (topSize N)
  bad : B N<F.card

theorem prepare (lo : 290≤N) (hi : N≤338) (hc : c∈Ground N) (law : Legal (Ground N) F)
    (bad : B N<F.card) (root : Shared F c (topSize N)) :
    ∃ H : Finset (Finset ℤ),∃ d L R : ℕ,∃ P T : Finset ℤ, Oriented N d L R H P T := by
  obtain ⟨H,d,L,R,P,T,copy,card,g⟩ := prepare_of_many hc law bad
    (fun S hs sm => Classical.byContradiction fun out => by
      have := initial lo hi law bad root S hs out
      unfold base at this;omega)
    (facing lo hi hc law bad root) (many lo hi hc law bad root)
  refine ⟨H,d,L,R,P,T,g,?_,by omega⟩
  rcases copy with ⟨eq,r⟩|⟨eq,r⟩
  · rwa [eq,r]
  rw [eq,r]
  exact GradeBelow.mirror root

end JSP233.GradeSlope
