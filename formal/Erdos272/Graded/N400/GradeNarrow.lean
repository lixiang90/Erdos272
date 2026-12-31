module

public import Erdos272.Graded.N400.GradeRangeLow
public import Erdos272.Graded.N400.GradeRangeHigh
public import Erdos272.Graded.N400.GradeRangeEarly
public import Erdos272.Graded.N400.GradeRangeLate

@[expose] public section
namespace JSP233.GradeRange
open StarCompletion GradeWindow GradeMass GradeLayers
open FirstSparseCut20258 PrivatePairExistence Density41 SparseSmall39 AnchorCompletion38
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {N m l d : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

def endSize (n : ℕ) := if n≤471 then 23 else 24

theorem under28 (lo : 400≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (bad : B N<F.card) (least : ∀ S∈F,3≤S.card) (cut : Cut N F m c T)
    (top : m<ceiling N) : m<28 := by
  unfold ceiling at top
  have limit := lt_of_lt_of_le top (min_le_right ..)
  by_cases small : N≤423
  · have u : m<32 := by
      by_cases low : N≤403
      · have p := lt_of_lt_of_le top (min_le_left ..)
        have q : cutoff N≤N/12 := Nat.sub_le ..
        unfold lastSize at p
        exact below fill32_400 lo low law bad least cut (by omega)
      exact below fill32_404 (by omega) small law bad least cut (by split_ifs at limit <;> omega)
    exact below fill28_400 lo small law bad least cut (by omega)
  by_cases low : N≤485
  · exact below fill28_424 (by omega) low law bad least cut (by split_ifs at limit <;> omega)
  exact below fill28_486 (by omega) hi law bad least cut (by split_ifs at limit <;> omega)

theorem exceed (lo : 400≤N) (hi : N≤698) (law : Legal (Ground N) F) (bad : B N<F.card)
    (least : ∀ S∈F,3≤S.card) (cut : Cut N F m c T) (top : m<ceiling N) :
    m<endSize N ∧ endSize N*(N+1)<(before F (endSize N)).card := by
  have first := under28 lo hi law bad least cut top
  unfold endSize
  split
  · rename_i sm
    have u := below fill25_400 lo sm law bad least cut (by omega)
    have b := fill23_400 lo sm law bad least
    have e := degreeBudget_closed N 25 (by omega) (by omega)
    rw [show Nat.choose 25 2=300 by decide] at e
    exact ⟨below fill23_400 lo sm law bad least cut (by omega),by omega⟩
  · have b := fill24_472 (by omega) hi law bad least
    have e := degreeBudget_closed N 27 (by omega) (by omega)
    rw [show Nat.choose 27 2=351 by decide] at e
    exact ⟨below fill24_472 (by omega) hi law bad least cut (by omega),by omega⟩

/-- The same count controls every cut at once. Charge m rows for the
members through the centre and one row for each possible avoiding size. -/
theorem earlier (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (ml : m<l) (many : l*(N+1)<(before F l).card) :
    ∃ r,m≤r ∧ r<l ∧ N+1<(layer F c r).card := by
  by_contra! no
  let I := Finset.Ico m l
  let D := RootPart (CrookedMembers F) c
  have sub : before F l⊆D∪I.biUnion (layer F c) := by
    intro S hs
    obtain ⟨a,h⟩ := Finset.mem_filter.mp hs
    by_cases key : c∈S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨a,key⟩)
    obtain ⟨p,q⟩ := Finset.mem_filter.mp a
    have low : m≤S.card := by
      by_contra! small
      exact small.not_ge (cut.minimum S (actual_sparse_membership.mpr
        ⟨p,q,by have := cut.sparse; omega⟩) key)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨S.card,Finset.mem_Ico.mpr ⟨low,h⟩,Finset.mem_filter.mpr ⟨a,key,rfl⟩⟩)
  have cap : D.card≤m*(N+1) := by
    have u := MixedOmitter20258.actual_degree law (actual_sparse_membership.mp cut.omitter).1 cut.misses
    rw [cut.size] at u
    apply u.trans
    simpa [DegreeBudget] using (Finset.sum_le_sum (s:=Finset.range m)
      (fun i _ => show N-i-2≤N+1 by omega))
  have counts (r) (hr : r∈I) : (layer F c r).card≤N+1 :=
    no r (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2
  have sum := Finset.card_biUnion_le.trans (Finset.sum_le_sum counts)
  rw [Finset.sum_const,smul_eq_mul,show I.card=l-m from Nat.card_Ico m l] at sum
  apply many.not_ge
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans ?_)
  exact (Nat.add_le_add cap sum).trans_eq (by rw [←Nat.add_mul,Nat.add_sub_of_le ml.le])

theorem crowded (lo : 400≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F m c T) (top : m<ceiling N) :
    ∃ r, m≤r ∧ r<endSize N ∧ N+1<(layer F c r).card := by
  have least (V) (v : V∈F) : 3≤V.card := by
    have := GradePair.minimum lo (by omega) law bad cut top V v
    split_ifs at this <;> omega
  obtain ⟨p,q⟩ := exceed lo hi law bad least cut top
  exact earlier law cut p q

/-- The interval does not depend on the ground size or the shortest
length. The remaining data allow comparison with the earlier floor. -/
theorem interval (lo : 400≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F m c T) (small : m≤cutoff N) :
    (7≤m ∧ m≤23) ∧ m<ceiling N ∧ ∃ r,m≤r ∧ r<endSize N ∧ N+1<(layer F c r).card := by
  have h : firstSize N<m ∧ m<lastSize N := by
    by_contra! fail
    exact bad.not_ge (cut_ends lo (by omega) law cut small (by omega))
  obtain ⟨v,mv,vt,_⟩ := heavy lo (by omega) law bad cut h.1 h.2
  have top := mv.trans_lt vt
  obtain ⟨r,mr,rt,many⟩ := crowded lo hi law bad cut top
  have l : 7≤m := by
    have := h.1
    unfold firstSize at this
    split_ifs at this <;> omega
  have u : m≤23 := by unfold endSize at rt; split at rt <;> omega
  exact ⟨⟨l,u⟩,top,r,mr,rt,many⟩

end JSP233.GradeRange
