module

public import Erdos272.Graded.N310.GradePeakSweep
import all Erdos272.Graded.N400.GradeDensePrefix
public import Erdos272.Graded.N310.GradeFourthForce
public import Erdos272.Graded.N310.GradeFourthHeight
import all Erdos272.Graded.N365.GradeBelowDual

@[expose] public section
namespace JSP233.GradePeak
open AnchorCompletion38 SourceBridge208 GradePacking GradeFork
open StarCompletion GradeWindow GradeMass GradeCharge GradeRelay
open FirstSparseCut20258 PrivatePairExistence Density41 SparseSmall39
open GradeSweep (D)
open GradeTern (three)
open GradeFour (four)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {N m v b : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T P : Finset ℤ}

/-- Past N members there is a proper overlap away from c. Reuse
the same singleton endpoint after erasing c from both witnesses. -/
theorem pair (hi : N≤317) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (lo : 4≤v) (sm : v<m) (many : N<(before F (v+1)).card) (miss : Miss F c v) :
    four F≤GradeFour.cost N 1 m+GradeFour.base N (v-1) (v-1) ∧
    three F≤GradeTern.cost N 1 m+GradeTern.base N (v-1) (v-1) := by
  have sparse := cut.sparse
  let C := before F (v+1)
  have i : C⊆CrookedMembers F := Finset.filter_subset _ _
  have size (V) (mem : V∈C) : V.card≤v := Nat.le_of_lt_succ (Finset.mem_filter.mp mem).2
  have root (V) (mem : V∈C) : c∈V := by
    obtain ⟨a,b⟩ := Finset.mem_filter.mp (i mem)
    have l := size V mem
    by_contra no
    have := cut.minimum V (actual_sparse_membership.mpr ⟨a,b,by omega⟩) no
    omega
  obtain ⟨P,hp,Q,hq,two,u,_⟩ := GradeRank.pair lo law i size many (by omega)
  have cp := root P hp
  have cq := root Q hq
  have a := size P hp
  have b := size Q hq
  have eq : (P.erase c∩Q.erase c).card=(P∩Q).card-1 := by
    rw [show P.erase c∩Q.erase c=(P∩Q).erase c by ext; simp; tauto,
      Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨cp,cq⟩)]
  have f := (Finset.mem_filter.mp (i hp)).1
  have g := (Finset.mem_filter.mp (i hq)).1
  constructor
  · have z := GradeFour.two (by omega) law cut sm miss (GradeFour.exact3 law f ⟨c,cp⟩)
      (GradeFour.exact3 law g ⟨c,cq⟩) cp cq (by omega : P.card≤v-1+1) (by omega : Q.card≤v-1+1) (by omega)
    simp only [Nat.add_zero,eq] at z
    apply z.trans
    apply Nat.add_le_add_left
    unfold GradeFour.joint GradeFour.tails
    exact (Nat.add_le_add_left (min_le_left ..) _).trans
      (GradeFour.endpoint (by omega) le_rfl (by omega) (by omega))
  · have z := GradeTern.two (by omega) law cut sm miss (GradeTern.exact3 law f ⟨c,cp⟩)
      (GradeTern.exact3 law g ⟨c,cq⟩) cp cq (by omega : P.card≤v-1+1) (by omega : Q.card≤v-1+1) (by omega)
    simp only [Nat.add_zero,eq] at z
    apply z.trans
    apply Nat.add_le_add_left
    unfold GradeTern.joint GradeTern.tails
    exact (Nat.add_le_add_left (min_le_left ..) _).trans
      (GradeTern.endpoint (by omega) le_rfl (by omega) (by omega))

end JSP233.GradePeak
