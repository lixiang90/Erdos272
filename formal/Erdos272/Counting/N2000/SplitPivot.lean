module

public import Erdos272.Counting.N2000.SplitSites

@[expose] public section
namespace JSP233.SplitWindow
open StarCompletion APGeometry APCount41 SourceBridge208 FarCapacity112
open CoverWindow (zone zone_sub zone_segment zone_area outside)
open scoped Classical BigOperators
set_option autoImplicit false

open DoubleWindow (Pivot)
open StrideWindow ConcentratedPopulation20258

def loss (n a k d w : ℕ) :=
  (if k+2<a ∧ (n-w)/(a-k-2)<d then 1 else 0) +
  (if 3*k+3<2*a ∧ (n-w)/(2*a-3*k-3)<d ∧ d≤second n a k then 1 else 0)

/-- A marked point excludes all but k+1 core sites from its zone. -/
theorem pivot_bound {n a k d : ℕ} {F H : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ}
    {t : ℤ} (law : Legal (Ground n) F) (pos : 0<d) (fits : d*a<n) (apos : 0<a)
    (core : ∀ S∈H,MaximumAPCore S (P S)) (large : ∀ S∈H,a+1≤(P S).card)
    (few : ∀ S∈H,(S\P S).card≤k) (p : Pivot F H P d t) :
    (∑ S∈H,(S\P S).card)+(∑ x∈Ground n, loss n a k d (zone F x).card)≤n*occupancy n a k d := by
  classical
  let C (x : ℤ) := H.filter (fun S => x∈S\P S)
  have lh : Legal (Ground n) H := ⟨fun S hs => law.1 S (p.sub hs),
    fun S hs T ht => law.2 S (p.sub hs) T (p.sub ht)⟩
  have full (x) : (C x).card≤occupancy n a k d := by
    have bound := ResidualOccupancy208.actual_cumulative_occupancy (b:=k+1) lh (by decide : 2≤2) P
      (fun S hs => maximum_core_is_maximal (core S hs)) (fun S hs => p.line S hs) p.hit (fun S hs => large S hs)
      (fun S hs R ap inc => (core S hs).2.2 R inc ap) (fun _ => StepClass208.ratio_two) x
    apply (Finset.card_le_card ?_).trans (bound.trans_eq ?_)
    · intro S hs
      obtain ⟨mem,mark⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨mem,mark,Nat.lt_succ_of_le (few S mem)⟩
    · simp only [occupancy,ResidualSpan208.Span,Nat.add_sub_cancel,Nat.reduceSub,Nat.div_one,←Nat.cast_mul (α:=ℤ)]
      split_ifs <;> omega
  have price (x : ℤ) (hx : x∈Ground n) :
      (C x).card + loss n a k d (zone F x).card ≤ occupancy n a k d := by
    let I := zone F x
    let w := I.card
    have hit : x∈I := Finset.mem_insert_self ..
    have pw : 0<w := Finset.card_pos.mpr ⟨_,hit⟩
    have base := full x
    have one : k+2<a → (n-w)/(a-k-2)<d → (C x).card=0 := by
      intro ha more
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem ?_)
      intro S hs
      obtain ⟨m,mark⟩ := Finset.mem_filter.mp hs
      have need := missed law (p.sub m) (core S m) (p.line S m) (large S m) (few S m) mark
      have room := outside pw pos (law.1 S (p.sub m) ((core S m).1 (p.hit S m)))
        ((core S m).1.trans (lh.1 S m)) (fun z hz => apAt_dvd_sub (p.line S m) (p.hit S m) hz)
        (zone_sub law hx) le_rfl (zone_segment F x)
      have q := (Nat.div_lt_iff_lt_mul (by omega : 0<a-k-2)).mp more
      rw [Nat.mul_comm] at q
      have := (Nat.div_lt_iff_lt_mul pos).mpr q
      dsimp [I,w] at *
      omega
    have two : 3*k+3<2*a → (n-w)/(2*a-3*k-3)<d → (C x).card≤1 := by
      intro ha more
      apply Finset.card_le_one.mpr
      intro S hS T hT
      obtain ⟨s,m⟩ := Finset.mem_filter.mp hS
      obtain ⟨u,v⟩ := Finset.mem_filter.mp hT
      by_contra ne
      have left := missed law (p.sub s) (core S s) (p.line S s) (large S s) (few S s) m
      have right := missed law (p.sub u) (core T u) (p.line T u) (large T u) (few T u) v
      have cap := MarkedCoreEnds20258.marked_overlap lh s u ne (maximum_core_is_maximal (core S s))
        (core T u).1 (p.line S s) (p.line T u) m (Finset.mem_sdiff.mp v).1 (few S s)
        (by decide : 2≤2) (fun _ => StepClass208.ratio_two) (fun U hu i => (core S s).2.2 U i hu)
      simp only [Nat.reduceSub,Nat.div_one] at cap
      have room := outside pw pos (lh.1 S s ((core S s).1 (p.hit S s)))
        (Finset.union_subset ((core S s).1.trans (lh.1 S s)) ((core T u).1.trans (lh.1 T u))) (by
          intro z hz
          rcases Finset.mem_union.mp hz with h|h
          · exact apAt_dvd_sub (p.line S s) (p.hit S s) h
          · exact apAt_dvd_sub (p.line T u) (p.hit T u) h)
        (zone_sub law hx) le_rfl (zone_segment F x)
      have card := Finset.card_union_add_card_inter (P S\I) (P T\I)
      have cmp : ((P S\I)∩(P T\I)).card≤(P S∩P T).card :=
        Finset.card_le_card (Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset)
      have eq : (P S\I)∪(P T\I)=(P S∪P T)\I := by ext; simp; tauto
      rw [eq] at card
      have q := (Nat.div_lt_iff_lt_mul (by omega : 0<2*a-3*k-3)).mp more
      rw [Nat.mul_comm] at q
      have := (Nat.div_lt_iff_lt_mul pos).mpr q
      dsimp [I,w] at *
      omega
    have sec : d≤second n a k ↔ d*(2*a-min k (a/2))<n := by
      unfold second
      rw [Nat.le_div_iff_mul_le (by have := min_le_right k (a/2); omega)]
      omega
    have solo : 1≤occupancy n a k d := by simp [occupancy,fits]
    have both (h : d≤second n a k) : occupancy n a k d=2 := by simp [occupancy,fits,sec.mp h]
    change (C x).card+loss n a k d w≤_
    unfold loss
    split
    · next h =>
      have := one h.1 h.2
      split
      · next i => have := both i.2.2; omega
      · omega
    · split
      · next h => have := two h.1 h.2.1; have := both h.2.2; omega
      · omega
  have sum := Finset.sum_le_sum price
  rw [Finset.sum_add_distrib,Finset.sum_const,ground_card,smul_eq_mul] at sum
  rw [ResidualPool208.incidence_identity H (Ground n) (fun S => S\P S)
    (fun S hs => Finset.sdiff_subset.trans (lh.1 S hs))]
  exact sum

#print axioms pivot_bound
end JSP233.SplitWindow
