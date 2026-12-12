module

public import Erdos272.Capacity.N18648.StridePrice
public import Erdos272.Arithmetic.N18730.RepricedColumns

@[expose] public section
namespace JSP233.StrideWindow
open StarCompletion PrivatePairExistence IntrinsicTriples208 FirstSparseCut20258
open PopulationRanges20258 PopulationBands20258 PopulationTariff20258
open ClusterWindow OverlapWindow
open scoped Classical BigOperators
set_option autoImplicit false

def charge (b : ℕ) (q : Source) :=
  (WindowCertificate.bill b q-discount b q.plan.table)/q.plan.scale+1

def common (m L : ℕ) (r : Row) : Prop :=
  shared m L r ∧ r.tariff.source.extras=[] ∧ r.tariff.source.plan.minimum≤m

def fits (m a b L : ℕ) (r : Row) : Prop :=
  let q := r.tariff.source
  let z := block a b m m L 0 r.price
  let s := if r.packed then z.length+1 else q.plan.minimum
  let v := charge b q+(if r.packed then q.plan.head*(2*b) else 0)
  AffineWindow.Valid z L r.upper s q.plan.head v

instance (m L : ℕ) (r : Row) : Decidable (common m L r) := by unfold common; infer_instance
instance (m a b L : ℕ) (r : Row) : Decidable (fits m a b L r) := by unfold fits; infer_instance

private theorem valid {m L : ℕ} {t : Test} (ok : ends m L t) : t.Valid m L := by
  cases t with
  | marks => exact ok
  | overlap v a h b =>
    obtain ⟨pos,mid,two,_,top,left,right⟩ := ok
    refine ⟨pos,mid,two,fun j => ?_⟩
    exact IntersectionDebit.convex (Nat.le_add_right ..) (by have := j.isLt; omega) top left right

/-- At a packed stage all short members have the same root. Charge the
entire short layer to the 2N bound, even if its own triple mass is zero. -/
theorem single {m a b L : ℕ} {r : Row} (room : m+1≤a)
    (uniform : common m L r) (paid : fits m a b L r) :
    Segment m a b L r.upper := by
  intro N F c T lo hi legal cut many few
  obtain ⟨⟨scale,tests,gate⟩,none,small⟩ := uniform
  let q := r.tariff.source
  let z := block a b m m L 0 r.price
  have source : q.Valid := r.tariff.sound
  change q.extras=[] at none
  rw [Source.Valid,ite_eq_left none] at source
  have bound : WindowCertificate.bill b q-discount b q.plan.table≤q.plan.scale*charge b q :=
    (Nat.lt_mul_div_succ _ scale).le
  unfold WindowCertificate.bill at bound
  rw [PopulationFees20258.bill_eq,none] at bound
  simp only [NaturalPopulation20258.weights,List.map_nil,List.sum_nil,Nat.mul_zero,Nat.add_zero] at bound
  have low : 161≤a := paid.1
  have high : b<2^16 := paid.2.2.1
  have two : 2≤m := paid.2.2.2.1
  have pay (A : Finset (Finset ℤ)) (sub : A⊆CrookedMembers F) (sz : ∀ S∈A,q.plan.minimum≤S.card) :=
    family source hi (by omega) (by omega) (by omega) legal sub sz cut.crooked many
      (fun t ht => valid (tests t ht)) bound
  apply AffineWindow.upper (z:=z) lo hi le_rfl le_rfl legal cut paid many few
  intro A sub sz
  by_cases pack : r.packed=true
  · rw [ite_eq_left pack] at gate ⊢
    let long := A.filter (fun S => q.plan.minimum≤S.card)
    let short := A.filter (fun S => ¬q.plan.minimum≤S.card)
    have card : long.card+short.card=A.card := Finset.card_filter_add_card_filter_not (s:=A) _
    have shortCap := RootedLayer.count (by omega) (by omega) (by omega) legal cut many gate
      ((Finset.filter_subset _ _ : short⊆A).trans sub)
      (fun S hs => Nat.lt_of_not_ge (Finset.mem_filter.mp hs).2)
    rw [RootedLayer.copies,ite_eq_left small,one_mul] at shortCap
    have large := pay long ((Finset.filter_subset _ _).trans sub) (fun S hs => (Finset.mem_filter.mp hs).2)
    have mono : (∑ S∈long,(Pool S).card)≤∑ S∈A,(Pool S).card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    have reserve := Nat.mul_le_mul_left q.plan.head (shortCap.trans (Nat.mul_le_mul_left 2 hi))
    change q.plan.head*A.card≤_+(charge b q+q.plan.head*(2*b))
    rw [←card,Nat.mul_add,←Nat.add_assoc]
    exact Nat.add_le_add (large.trans (Nat.add_le_add_right mono _)) reserve
  · rw [ite_eq_right pack] at sz
    rw [ite_eq_right pack,Nat.add_zero]
    exact pay A sub sz

private theorem segment {m a b L U : ℕ} (room : m+1≤a) (rs : List Row)
    (same : steps (fun l r => decide (common m l r)) (fun _ => true) L rs=true)
    (localPrice : steps (fun l r => decide (fits m a b l r)) (fun l => decide (l=U)) L rs=true) :
    Segment m a b L U := by
  induction rs generalizing L with
  | nil =>
    have eq : L=U := of_decide_eq_true localPrice
    subst L
    intro N F c T _ _ _ _ many few
    exact False.elim ((not_le_of_gt many) few)
  | cons r rs ih =>
    simp only [steps,Bool.and_eq_true,decide_eq_true_eq] at same localPrice
    exact join_population (single room same.1 localPrice.1) (ih same.2 localPrice.2)

def checks (m b : ℕ) (rs : List Row) : ℕ → List ℕ → Bool
  | a, [] => decide (b<a)
  | a, h::hs => decide (m+1≤a) &&
      steps (fun l r => decide (fits m a h l r)) (fun l => decide (l=(m-1)*m+1)) 0 rs &&
      checks m b rs (h+1) hs

theorem certifyCuts {m a b : ℕ} (two : 2≤m) (rs : List Row) (hs : List ℕ)
    (common : steps (fun l r => decide (common m l r)) (fun _ => true) 0 rs=true)
    (ok : checks m b rs a hs=true) : Win m a b := by
  induction hs generalizing a with
  | nil =>
    have empty : b<a := of_decide_eq_true ok
    intro N F c T lo hi
    omega
  | cons h hs ih =>
    simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact join_ground (complete two (by omega) (segment ok.1.1 rs common ok.1.2)) (ih ok.2)

end JSP233.StrideWindow
