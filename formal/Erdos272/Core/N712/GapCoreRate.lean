module

public import Erdos272.Core.N712.GapCoreCount
public import Erdos272.Core.N736.TwoMarksSource

@[expose] public section
namespace JSP233.GapCore
open StarCompletion APGeometry SourceBridge208 NearAP36 IntrinsicTriples208
open ActualRun200000 CoreNormal200000 PairPool200000 ActualCorePairs200000
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

def threshold (a : ℕ) := if a≤13 then 4 else 5
def unit (a : ℕ) := ([34,44,50,57,64,77,84,100,108,119,128] : List ℕ).getD (a-11) 0

/-- Each exterior point is at most one below its target. A loss forces
the point four core steps from the endpoint to be present, and that
point's surplus pays for all possible losses at once. -/
private theorem check : ∀ a∈Finset.Icc 11 21,
    unit a ≤ away a (threshold a) ∧
    ∀ u∈Finset.Icc 1 (threshold a), unit a ≤ near a u + 1 ∧
      (unit a ≤ near a u ∨ (2<u ∧ unit a + threshold a ≤ near a 2 + 1)) := by
  decide +kernel

private theorem pool_average {X : Finset ℤ} {f : ℤ → ℕ} {b k : ℕ}
    (small : X.card ≤ k)
    (rate : ∀ x∈X, b ≤ f x + 1 ∧ (f x < b → ∃ y∈X, b + k ≤ f y + 1)) :
    X.card*b ≤ ∑ x∈X, f x := by
  by_cases paid : ∀ x∈X, b ≤ f x
  · simpa using (Finset.sum_le_sum paid : (∑ _∈X, b) ≤ ∑ x∈X, f x)
  push Not at paid
  obtain ⟨x,hx,short⟩ := paid
  obtain ⟨y,hy,extra⟩ := (rate x hx).2 short
  have rest : (X.erase y).card*b ≤ (∑ z∈X.erase y, f z) + (X.erase y).card := by
    have h : (∑ _∈X.erase y, b) ≤ ∑ z∈X.erase y, (f z + 1) :=
      Finset.sum_le_sum fun z hz => (rate z (Finset.mem_of_mem_erase hz)).1
    simpa only [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,mul_one] using h
  have size := Finset.card_erase_add_one hy
  rw [←Finset.sum_erase_add _ f hy, ←size, add_mul, one_mul]
  omega

theorem first {S P : Finset ℤ} {p d : ℤ} (hd : 0<d) (hp : MaximalAPCore S P)
    (atP : APAt d p P) (lo : 11≤P.card) (hi : P.card≤21)
    (small : (S \ P).card≤threshold P.card) :
    (S \ P).card*unit P.card ≤ ((S \ P).biUnion (PointTriples S P)).card := by
  rw [Finset.card_biUnion (point_triples_disjoint S P)]
  obtain ⟨far,nearby⟩ := check _ (Finset.mem_Icc.mpr ⟨lo,hi⟩)
  apply pool_average small
  intro x hx
  rw [point_triples_card (Finset.mem_sdiff.mp hx).2]
  obtain ⟨n⟩ := actual_normalization hd (x-p)
  by_cases absent : n.h=1 → (line S P x n.g 2).card≤1
  · have enough := far.trans (away_bound n hp atP hx small absent)
    exact ⟨by omega, fun h => False.elim (not_lt.mpr enough h)⟩
  push Not at absent
  obtain ⟨one,many⟩ := absent
  have eq : d=n.g := by simpa only [one,Nat.cast_one,one_mul] using n.step_eq
  have dv : d∣x-p := by rw [eq]; exact ⟨n.ell,n.point_eq.trans (mul_comm ..)⟩
  have touch : (P∩Run S (d*2) x).Nonempty := by
    rw [eq]
    apply Finset.card_pos.mp
    simpa only [line,Nat.cast_ofNat] using (show 0<(line S P x n.g 2).card by omega)
  obtain ⟨v,u,nz,pos,cap,hole,grid,before⟩ := close hp atP hx dv touch
  have here := near_bound hp.1 (Finset.mem_sdiff.mp hx).1 nz pos hole grid
  obtain ⟨floor,alt⟩ := nearby _ (Finset.mem_Icc.mpr ⟨pos,cap.trans small⟩)
  refine ⟨by omega,?_⟩
  intro short
  obtain ⟨large,bonus⟩ := alt.resolve_left (by omega)
  let y := x+v*(2*((u:ℤ)-2))
  have hy : y∈S \ P := by
    have h := before (u-2) (by omega)
    rw [Nat.cast_sub (by omega : 2≤u),Nat.cast_ofNat] at h
    exact h
  refine ⟨y,hy,?_⟩
  rw [point_triples_card (Finset.mem_sdiff.mp hy).2]
  have extra := near_bound (u:=2) hp.1 (Finset.mem_sdiff.mp hy).1 nz (by decide)
    (by rw [show y+v*(2*((2:ℕ):ℤ)-1)=x+v*(2*(u:ℤ)-1) by unfold y; push_cast; ring];exact hole)
    (by
      intro i hi
      rw [show y+v*(2*((2:ℕ):ℤ)+i)=x+v*(2*(u:ℤ)+i) by unfold y; push_cast; ring]
      exact grid i hi)
  exact bonus.trans (Nat.add_le_add_right extra 1)

open TwoMarksSieve

private theorem separate (S P : Finset ℤ) :
    Disjoint ((S \ P).biUnion (PointTriples S P))
      (((S \ P).powersetCard 2).biUnion (Joined S P)) := by
  apply Finset.disjoint_left.mpr
  intro R h k
  obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp h
  obtain ⟨Q,hq,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨A,ha,hj⟩ := Finset.mem_biUnion.mp k
  have sub : A⊆{x} := by
    rw [←(Finset.mem_filter.mp hj).2]
    intro y hy
    obtain ⟨m,o⟩ := Finset.mem_sdiff.mp hy
    exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp m).resolve_right
      (fun h => o ((good_pair_data hq).1 h)))
  have := Finset.card_le_card sub
  rw [(Finset.mem_powersetCard.mp ha).2,Finset.card_singleton] at this
  omega

def extra (a e : ℕ) := if 12≤a ∧ a≤15 then e.choose 2*2 else 0

theorem source {S : Finset ℤ} (two : 2≤S.card)
    (lo : 11≤MaxAPSize S) (hi : MaxAPSize S≤21) (small : Defect S≤threshold (MaxAPSize S)) :
    Defect S * unit (MaxAPSize S)+extra (MaxAPSize S) (Defect S)≤(Pool S).card := by
  obtain ⟨P,d,p,hd,sub,sz,hp,atP,grid⟩ := actual_source_core two
  have size : (S \ P).card=Defect S := by rw [Finset.card_sdiff_of_subset sub,sz]; rfl
  have base := first hd hp atP (by omega) (by omega) (by rw [size,sz];exact small)
  rw [size,sz] at base
  unfold extra
  split
  swap
  · rw [add_zero];exact base.trans (Finset.card_le_card (point_union_subset S P))
  rename_i condition
  obtain ⟨lo,hi⟩ := condition
  let A := (S \ P).powersetCard 2
  have dis : (A : Set (Finset ℤ)).PairwiseDisjoint (Joined S P) := by
    intro Q _ R _ ne
    apply Finset.disjoint_left.mpr
    intro W a b
    exact ne ((Finset.mem_filter.mp a).2.symm.trans (Finset.mem_filter.mp b).2)
  have each (Q) (h : Q∈A) : 2≤(Joined S P Q).card := by
    obtain ⟨u,v⟩ := Finset.mem_powersetCard.mp h
    obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp v
    have ex := u (Finset.mem_insert_self _ _)
    have ey := u (show y∈({x,y} : Finset ℤ) by simp)
    rcases lt_or_gt_of_ne ne with xy|yx
    · exact joined hd hp atP grid lo hi xy ex ey
    rw [Finset.pair_comm]
    exact joined hd hp atP grid lo hi yx ey ex
  have cap : A.card*2≤(A.biUnion (Joined S P)).card := by
    rw [Finset.card_biUnion dis]
    exact (show A.card*2=∑ _Q∈A,2 by simp).le.trans (Finset.sum_le_sum each)
  have sub2 : A.biUnion (Joined S P) ⊆ Pool S := by
    intro Q h
    obtain ⟨R,_,r⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp r).1
  have sum := Nat.add_le_add base cap
  have price := (Finset.card_union_of_disjoint (separate S P)).ge.trans
    (Finset.card_le_card (Finset.union_subset (point_union_subset S P) sub2))
  have digits : A.card=(Defect S).choose 2 := by unfold A; rw [Finset.card_powersetCard,size]
  rw [digits] at sum
  exact sum.trans price

#print axioms source
end
end JSP233.GapCore
