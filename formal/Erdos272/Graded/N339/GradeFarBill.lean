module

public import Erdos272.Graded.N339.GradeFarCodes
import all Erdos272.Graded.N365.GradeRemote
import all Erdos272.Core.N712.GapCoreRate

@[expose] public section
namespace JSP233.GradeDistant
open StarCompletion APGeometry APCount41 IntrinsicTriples208 ActualAPCount208 TripleCodes208
open SourceBridge208 NearAP36 ActualRun200000 CoreNormal200000 PairPool200000
open ActualCorePairs200000 CorePairHull200000 RunTrace200000 GradeOrbit
open TwoMarksSieve
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {d p x y z a b c g w : ℤ} {S P Q R : Finset ℤ} {E : ℕ}

/-- Separated sites supply both kinds of private triples. -/
def price (a e E : ℕ) :=
  e*remote a E+e.choose 2*(a-(width a e E).choose 2)

theorem charge (hp : MaximalAPCore S P) (atP : APAt d p P)
    (aligned : S⊆line S d p) (far : ¬Close E S P d) :
    price P.card (S\P).card E≤(Pool S).card := by
  have base : (S\P).card*remote P.card E≤((S\P).biUnion (PointTriples S P)).card := by
    rw [Finset.card_biUnion (point_triples_disjoint S P)]
    refine le_trans (by simp : (S\P).card*remote P.card E≤∑ _x∈S\P,remote P.card E)
      (Finset.sum_le_sum ?_)
    intro x hx
    rw [point_triples_card (Finset.mem_sdiff.mp hx).2]
    exact GradeOrbit.distant hp atP hx (Finset.mem_filter.mp (aligned (Finset.mem_sdiff.mp hx).1)).2 far
  let extra := P.card-(width P.card (S\P).card E).choose 2
  let A := (S \ P).powersetCard 2
  have dis : (A : Set (Finset ℤ)).PairwiseDisjoint (Joined S P) := by
    intro Q _ R _ ne
    apply Finset.disjoint_left.mpr
    intro W a b
    exact ne ((Finset.mem_filter.mp a).2.symm.trans (Finset.mem_filter.mp b).2)
  have each (Q) (h : Q∈A) : extra≤(Joined S P Q).card := by
    obtain ⟨u,v⟩ := Finset.mem_powersetCard.mp h
    obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp v
    have ex := u (Finset.mem_insert_self _ _)
    have ey := u (show y∈({x,y} : Finset ℤ) by simp)
    rcases lt_or_gt_of_ne ne with xy|yx
    · exact GradeDistant.joined atP hp.1 aligned far xy ex ey
    rw [Finset.pair_comm]
    exact GradeDistant.joined atP hp.1 aligned far yx ey ex
  have cap : A.card*extra≤(A.biUnion (Joined S P)).card := by
    rw [Finset.card_biUnion dis]
    exact (show A.card*extra=∑ _Q∈A,extra by simp).le.trans (Finset.sum_le_sum each)
  have sub2 : A.biUnion (Joined S P) ⊆ Pool S := by
    intro Q h
    obtain ⟨R,_,r⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp r).1
  have sum := Nat.add_le_add base cap
  have price := (Finset.card_union_of_disjoint (GapCore.separate S P)).ge.trans
    (Finset.card_le_card (Finset.union_subset (point_union_subset S P) sub2))
  unfold A at sum
  rw [Finset.card_powersetCard] at sum
  exact sum.trans price

end
end JSP233.GradeDistant
