module

public import Erdos272.Counting.N724.FlankOutside

@[expose] public section
namespace JSP233.FlankTrace
open PrimitiveWindow (disjoint_sites paid_sites)
open DescentTrace (segment)
open StarCompletion EdgeWindow
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

def middle (x y : ℤ) (W : Finset ℤ) := segment x y W \ {x,y}

theorem internal {x y : ℤ} {g q : ℕ} {W : Finset ℤ} (gap : y-x=(g:ℤ))
    (gp : 0<g) (div : q∣g) (hq : 1<q) (reach : Reach x y (g/q) (segment x y W)) :
    q.totient ≤ (PrimitiveWindow.sites x g q (middle x y W)).card := by
  apply (paid_sites gap gp div reach).trans
  apply Finset.card_le_card
  intro z hz
  obtain ⟨m,h⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨m,?_⟩,h⟩
  have low := Nat.div_lt_self gp hq
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rintro (rfl|rfl)
  · simp at h
    omega
  · rw [gap,Int.toNat_natCast,Nat.gcd_self] at h
    omega

theorem distinct {x y : ℤ} {g : ℕ} (gap : y-x=(g:ℤ)) (gp : 0<g) {W : Finset ℤ}
    (hx : x∈W) (hy : y∈W) :
    (∑ q∈g.divisors,((PrimitiveWindow.sites x g q (middle x y W)).card+
      ((outside x y g q 2 W).card+(outside x y g q 3 W).card)))+2 ≤ W.card := by
  let edge := fun q => outside x y g q 2 W ∪ outside x y g q 3 W
  have pos {q} (h : q∈g.divisors) : 0<g/q :=
    Nat.div_pos (Nat.le_of_dvd gp (Nat.dvd_of_mem_divisors h)) (Nat.pos_of_mem_divisors h)
  have different (q r) : Disjoint (outside x y g q 2 W) (outside x y g r 3 W) := by
    apply Finset.disjoint_left.mpr
    intro z h k
    have a := (Finset.mem_filter.mp h).2
    have b := (Finset.mem_filter.mp k).2
    omega
  have dis : Set.Pairwise (↑g.divisors) (fun q r => Disjoint (edge q) (edge r)) := by
    intro q hq r hr ne
    apply Finset.disjoint_left.mpr
    intro z h k
    have eq : g/q=g/r := by
      rcases Finset.mem_union.mp h with a|a <;> rcases Finset.mem_union.mp k with b|b <;>
        have u := (Finset.mem_filter.mp a).2 <;> have v := (Finset.mem_filter.mp b).2 <;> omega
    apply ne
    apply Nat.eq_of_mul_eq_mul_left (pos hq)
    rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hq),eq,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hr)]
  have inc : g.divisors.biUnion edge⊆W\segment x y W := by
    intro z hz
    obtain ⟨q,_,mem⟩ := Finset.mem_biUnion.mp hz
    rcases Finset.mem_union.mp mem with h|h <;> obtain ⟨zw,e,_⟩ := Finset.mem_filter.mp h <;>
      exact Finset.mem_sdiff.mpr ⟨zw,fun h => by have := (Finset.mem_filter.mp h).2; omega⟩
  have count (q) : (outside x y g q 2 W).card+(outside x y g q 3 W).card=(edge q).card :=
    (Finset.card_union_of_disjoint (different q q)).symm
  simp_rw [count]
  rw [Finset.sum_add_distrib,←Finset.card_biUnion dis]
  have bound := Nat.add_le_add (disjoint_sites gp x (middle x y W)) (Finset.card_le_card inc)
  have anchors : ({x,y} : Finset ℤ) ⊆ segment x y W := Finset.insert_subset_iff.mpr
    ⟨Finset.mem_filter.mpr ⟨hx,by omega⟩,Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hy,by omega⟩)⟩
  have size := Finset.card_sdiff_add_card_eq_card anchors
  rw [Finset.card_pair (by omega : x≠y)] at size
  have := Finset.card_sdiff_add_card_eq_card (show segment x y W⊆W from Finset.filter_subset _ _)
  unfold middle at *
  omega

#print axioms distinct
end
end JSP233.FlankTrace
