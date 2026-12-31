module

public import Erdos272.Graded.N400.GradeMinor
import all Erdos272.Core.N712.GapCoreRate

@[expose] public section
namespace JSP233.GradeMinor
open StarCompletion APGeometry SourceBridge208 NearAP36 IntrinsicTriples208
open ActualRun200000 CoreNormal200000 PairPool200000 ActualCorePairs200000
open GapCore (line near away away_bound near_bound close)
open TwoMarksSieve
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Keep the actual number of exterior points when bounding the
single-point contribution. Two-mark triples are counted separately. -/
def rate (a e : ℕ) :=
  if a=9 then if e≤3 then 22 else 20
  else if a=10 then if e≤2 then 31 else if e=3 then 29 else 26
  else if a=12 ∧ e≤3 then 45 else GapCore.unit a

private theorem check : ∀ a∈Finset.Icc 9 12,∀ e∈Finset.Icc 1 4,
    rate a e≤away a e ∧ ∀ u∈Finset.Icc 1 e,rate a e≤near a u := by decide +kernel

private theorem first {S P : Finset ℤ} {p d : ℤ} (hd : 0<d) (hp : MaximalAPCore S P)
    (atP : APAt d p P) (lo : 9≤P.card) (hi : P.card≤15) {e : ℕ}
    (sz : (S\P).card=e) (small : e≤4) :
    (S\P).card*rate P.card e≤((S\P).biUnion (PointTriples S P)).card := by
  by_cases wide : 13≤P.card
  · rw [show rate P.card e=GapCore.unit P.card by unfold rate;split_ifs <;> omega]
    exact GapCore.first hd hp atP (by omega) (by omega)
      (by unfold GapCore.threshold;split <;> omega)
  have hi : P.card≤12 := by omega
  rw [Finset.card_biUnion (point_triples_disjoint S P)]
  refine le_trans (by simp : (S\P).card*rate P.card e≤∑ _x∈S\P,rate P.card e)
    (Finset.sum_le_sum ?_)
  intro x hx
  have pos := Finset.card_pos.mpr (show (S\P).Nonempty from ⟨x,hx⟩)
  obtain ⟨far,nearby⟩ := check _ (Finset.mem_Icc.mpr ⟨lo,hi⟩) e (Finset.mem_Icc.mpr ⟨by omega,small⟩)
  rw [point_triples_card (Finset.mem_sdiff.mp hx).2]
  obtain ⟨n⟩ := actual_normalization hd (x-p)
  by_cases absent : n.h=1 → (line S P x n.g 2).card≤1
  · exact far.trans (away_bound n hp atP hx sz.le absent)
  push Not at absent
  obtain ⟨one,many⟩ := absent
  have eq : d=n.g := by simpa only [one,Nat.cast_one,one_mul] using n.step_eq
  have dv : d∣x-p := by rw [eq]; exact ⟨n.ell,n.point_eq.trans (mul_comm ..)⟩
  have touch : (P∩Run S (d*2) x).Nonempty := by
    rw [eq]
    apply Finset.card_pos.mp
    simpa only [line,Nat.cast_ofNat] using (show 0<(line S P x n.g 2).card by omega)
  obtain ⟨v,u,nz,pos,cap,hole,grid,_⟩ := close hp atP hx dv touch
  have here := near_bound hp.1 (Finset.mem_sdiff.mp hx).1 nz pos hole grid
  exact (nearby _ (Finset.mem_Icc.mpr ⟨pos,cap.trans sz.le⟩)).trans here

def pay (a e : ℕ) := min (e*rate a e+e.choose 2*pairs a) (5*RowSieve.unit a)

private theorem source {S : Finset ℤ} (two : 2≤S.card)
    (lo : 9≤MaxAPSize S) (hi : MaxAPSize S≤15) (small : Defect S≤4) :
    pay (MaxAPSize S) (Defect S)≤(Pool S).card := by
  obtain ⟨P,d,p,hd,sub,sz,hp,atP,grid⟩ := actual_source_core two
  have size : (S \ P).card=Defect S := by rw [Finset.card_sdiff_of_subset sub,sz]; rfl
  have base := first hd hp atP (by omega) (by omega) size small
  rw [size,sz] at base
  let A := (S \ P).powersetCard 2
  have dis : (A : Set (Finset ℤ)).PairwiseDisjoint (Joined S P) := by
    intro Q _ R _ ne
    apply Finset.disjoint_left.mpr
    intro W a b
    exact ne ((Finset.mem_filter.mp a).2.symm.trans (Finset.mem_filter.mp b).2)
  have each (Q) (h : Q∈A) : pairs (MaxAPSize S)≤(Joined S P Q).card := by
    obtain ⟨u,v⟩ := Finset.mem_powersetCard.mp h
    obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp v
    have ex := u (Finset.mem_insert_self _ _)
    have ey := u (show y∈({x,y} : Finset ℤ) by simp)
    rcases lt_or_gt_of_ne ne with xy|yx
    · exact coupled hd hp atP grid lo (size.le.trans small) (by omega) xy ex ey
    rw [Finset.pair_comm]
    exact coupled hd hp atP grid lo (size.le.trans small) (by omega) yx ey ex
  have cap : A.card*pairs (MaxAPSize S)≤(A.biUnion (Joined S P)).card := by
    rw [Finset.card_biUnion dis]
    exact (show A.card*pairs (MaxAPSize S)=∑ _Q∈A,pairs (MaxAPSize S) by simp).le.trans (Finset.sum_le_sum each)
  have sub2 : A.biUnion (Joined S P) ⊆ Pool S := by
    intro Q h
    obtain ⟨R,_,r⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp r).1
  have sum := Nat.add_le_add base cap
  have price := (Finset.card_union_of_disjoint (GapCore.separate S P)).ge.trans
    (Finset.card_le_card (Finset.union_subset (point_union_subset S P) sub2))
  have digits : A.card=(Defect S).choose 2 := by unfold A; rw [Finset.card_powersetCard,size]
  rw [digits] at sum
  exact (min_le_left ..).trans (sum.trans price)

def value (a e : ℕ) :=
  if 9≤a ∧ a≤15 ∧ e≤4 then max (pay a e) (GapCore.value a e) else GapCore.value a e

private theorem rising : ∀ a∈Finset.Icc 9 15,∀ e∈Finset.Icc 0 4,
    pay a e≤5*RowSieve.unit a ∧ pay a e≤GapCore.value 16 e ∧
    ∀ t∈Finset.Icc a 15,∀ b∈Finset.Icc e 4,pay a e≤pay t b := by decide +kernel

theorem intrinsic {N t e : ℕ} {S : Finset ℤ} (hi : N≤2^18) (inside : S⊆Ground N)
    (bad : ¬IsAP S) (two : 2≤S.card) (top : S.card≤225)
    (core : t≤MaxAPSize S) (few : e≤Defect S) : value t e≤(Pool S).card := by
  have old := GapCore.intrinsic hi inside bad two top core few
  unfold value
  split
  swap
  · exact old
  next ok =>
    obtain ⟨lo,lim,k⟩ := ok
    refine max_le ?_ old
    obtain ⟨many,big,mono⟩ := rising _ (Finset.mem_Icc.mpr ⟨lo,lim⟩) e
      (Finset.mem_Icc.mpr ⟨Nat.zero_le _,k⟩)
    by_cases wide : 16≤MaxAPSize S
    · exact big.trans (GapCore.intrinsic hi inside bad two top wide few)
    by_cases more : 5≤Defect S
    · exact many.trans (RowSieve.intrinsic two top core more)
    exact (mono _ (Finset.mem_Icc.mpr ⟨core,by omega⟩) _
      (Finset.mem_Icc.mpr ⟨few,by omega⟩)).trans (source two (lo.trans core) (by omega) (by omega))

end
end JSP233.GradeMinor
