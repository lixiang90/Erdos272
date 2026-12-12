module

public import Erdos272.Certificates.N12000.PowerCharge
public import Erdos272.Arithmetic.FastSource208
public import Erdos272.Counting.N19016.AffineWindow
public import Erdos272.Counting.N19227.FiniteCuts19227

@[expose] public section
namespace JSP233.SourceWindow
open AnchorWindow PowerWindow
open StarCompletion PrivatePairExistence SourceBridge208 FirstSparseCut20258
open PopulationRanges20258 PopulationBands20258 IntrinsicTriples208
open scoped Classical BigOperators
set_option autoImplicit false

/-- Moving to the upper end of the core interval can only lose anchor credit.
Above defect 17 no mark is applicable, and all other credits are increasing. -/
private theorem compare {rs : List Row} {c d t e : ℕ} (valid : rs.all Row.valid=true)
    (upper : c≤t) (lower : e≤d) (stable : d=e ∨ 17<e) : pay rs t e≤pay rs c d := by
  induction rs with
  | nil => exact le_rfl
  | cons z rs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at valid
    apply Nat.add_le_add _ (ih valid.2)
    cases z with
    | mark k w =>
      have lim : k≤17 := of_decide_eq_true valid.1
      rcases stable with rfl|h
      · exact le_rfl
      · simp only [Row.pay,ite_eq_right (by omega : ¬e≤k),Nat.zero_le]
    | pin a k w =>
      by_cases hit : t≤a
      · simp only [Row.pay,ite_eq_left hit,ite_eq_left (upper.trans hit)]
        exact Nat.mul_le_mul_left _ (min_le_min le_rfl lower)
      · simp only [Row.pay,ite_eq_right hit,Nat.zero_le]

/-- If the core has size at most b, every denominator from b to l-1
contributes the full interval multiplicity at the lower size l. -/
def tailFloor (l b : ℕ) := FastSource208.fastPhysicalK UniformNumeric84364.phi l (l-b)

theorem tail_le {S : Finset ℤ} {l b : ℕ} (base : 2≤l) (big : l≤S.card) (top : S.card≤225)
    (short : MaxAPSize S≤b) : tailFloor l b≤(Pool S).card := by
  have phi (q : ℕ) (hq : q≤l) : UniformNumeric84364.phi q=q.totient :=
    (UniformBridge84364.phi_eq (by omega)).trans (FastDecode208.phi_correct q (by omega))
  unfold tailFloor
  rw [FastSource208.fastPhysicalK_eq phi le_rfl]
  apply le_trans _ (actual_source_of_defect (base.trans big) le_rfl)
  unfold PureSource208.physicalK
  apply le_trans (Finset.sum_le_sum (s:=Finset.Ico (l-(l-b)) l) (fun q _ =>
    Nat.mul_le_mul_left q.totient (PureSource208.intervalMultiplicity_mono_size q big)))
  apply Finset.sum_le_sum_of_subset
  intro q h
  rw [Finset.mem_Ico] at h ⊢
  unfold Defect
  omega

def interval (rs : List Row) (l h a b : ℕ) : Bool :=
  (List.range 18).all fun i =>
    let e := max (i+1) (l-b)
    decide (h≤max (e*unit a) (tailFloor l b)+pay rs b e)

def grid (rs : List Row) (l h : ℕ) : ℕ → List ℕ → Bool
  | a, [] => SourceWindow.interval rs l h a 225
  | a, b::bs => SourceWindow.interval rs l h a b && grid rs l h (b+1) bs

private theorem point {rs : List Row} {l h a : ℕ} {S : Finset ℤ}
    (ok : rs.all Row.valid=true) (base : 19≤l) (big : l≤S.card)
    (top : S.card≤225) (bad : ¬IsAP S) (start : a≤MaxAPSize S)
    {bs : List ℕ} (checks : SourceWindow.grid rs l h a bs=true) :
    h≤(Pool S).card+pay rs (MaxAPSize S) (Defect S) := by
  have pos := MixedCore200000.crooked_defect_positive (by omega : 2≤S.card) bad
  have core := maxAPSize_le_card S
  have cell {j b : ℕ} (low : j≤MaxAPSize S) (high : MaxAPSize S≤b)
      (checked : SourceWindow.interval rs l h j b=true) : h≤(Pool S).card+pay rs (MaxAPSize S) (Defect S) := by
    let i := min 17 (Defect S-1)
    let e := max (i+1) (l-b)
    have test : h≤max (e*unit j) (tailFloor l b)+pay rs b e := of_decide_eq_true (List.all_eq_true.mp checked i
      (List.mem_range.mpr (by dsimp only [i]; omega)))
    have few : e≤Defect S := by unfold e i Defect; unfold Defect at pos; omega
    have stable : Defect S=e ∨ 17<e := by unfold e i; omega
    exact test.trans (Nat.add_le_add (max_le (intrinsic (by omega) top low few)
      (tail_le (by omega) big top high)) (compare ok high few stable))
  induction bs generalizing a with
  | nil => exact cell start (core.trans top) checks
  | cons b bs ih =>
    simp only [SourceWindow.grid,Bool.and_eq_true] at checks
    by_cases le : MaxAPSize S≤b
    · exact cell start le checks.1
    · exact ih (by omega) checks.2

theorem certify {l r a b h : ℕ} (rs : List Row) (bs : List ℕ)
    (low : 19≤l) (tall : h≤UniformNumeric84364.value 226) (ok : rs.all Row.valid=true)
    (checks : SourceWindow.grid rs l h 2 bs=true)
    (high : b≤13000)
    (bound : AffineWindow.Valid (block a b l r 0 0 h) 0 ((r-1)*r+1) l h (bill rs b l r)) :
    FiniteCuts19227.Band l r a b := by
  classical
  intro m ml mr
  have small : b<2^16 := bound.2.2.1
  have left : 161≤a := bound.1
  apply complete (by omega) (by omega)
  intro N F c T lo hi legal cut many few
  have up := Nat.mul_le_mul_right (N-2) (Nat.add_le_add_right
    (Nat.mul_le_mul (Nat.sub_le_sub_right mr 1) mr) 1)
  apply AffineWindow.upper (z:=block a b l r 0 0 h) lo hi ml mr legal cut bound many (few.trans up)
  intro A sub big
  let C := A.filter fun S => S.card≤225
  have inside : A⊆F := sub.trans (Finset.filter_subset _ _)
  have credit := PowerWindow.pay_bound (A:=C) (by omega) legal cut hi low (by omega) mr
    ((Finset.filter_subset _ _).trans inside) (fun S hs => big S (Finset.mem_filter.mp hs).1)
    (fun S hs => (Finset.mem_filter.mp hs).2) ok
  have each (S) (hs : S∈A) : h≤(Pool S).card+(if S.card≤225 then pay rs (MaxAPSize S) (Defect S) else 0) := by
    have bad := (Finset.mem_filter.mp (sub hs)).2
    split
    · next top => exact point ok low (big S hs) top bad (two_le_maxAPSize (by have := big S hs; omega)) checks
    · next large => exact (UniformCardPool20258.pool_floor (by omega : N≤2^18) (legal.1 S (inside hs))
        bad (by decide : 4≤226) (by decide) (by omega) tall).trans (Nat.le_add_right ..)
  have sum := Finset.sum_le_sum each
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm A.card,Finset.sum_add_distrib,←Finset.sum_filter] at sum
  exact sum.trans (Nat.add_le_add_left credit _)

#print axioms certify
def tests (rs : List Row) (l r h b : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (b<a)
  | a, n::ns => decide (n≤13000 ∧ AffineWindow.Valid (block a n l r 0 0 h)
      0 ((r-1)*r+1) l h (bill rs n l r)) && tests rs l r h b (n+1) ns

/-- All grounds use the same pointwise estimate. Only the aggregate
cost and the chord endpoints are checked at the indicated subdivisions. -/
theorem bands {l r a b h : ℕ} (rs : List Row) (bs ns : List ℕ)
    (low : 19≤l) (tall : h≤UniformNumeric84364.value 226) (ok : rs.all Row.valid=true)
    (checks : SourceWindow.grid rs l h 2 bs=true) (fees : tests rs l r h b a ns=true) :
    FiniteCuts19227.Band l r a b := by
  induction ns generalizing a with
  | nil =>
    have empty : b<a := of_decide_eq_true fees
    intro m ml mr N F c T lo hi
    omega
  | cons n ns ih =>
    simp only [tests,Bool.and_eq_true,decide_eq_true_eq] at fees
    intro m ml mr
    exact join_ground (SourceWindow.certify rs bs low tall ok checks fees.1.1 fees.1.2 m ml mr) (ih fees.2 m ml mr)

end JSP233.SourceWindow
