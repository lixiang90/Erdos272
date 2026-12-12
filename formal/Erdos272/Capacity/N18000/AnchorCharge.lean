module

public import Erdos272.Counting.N18000.AnchorMass
public import Erdos272.Counting.N18648.StrideBudget
public import Erdos272.Arithmetic.N20258.PopulationFees20258
public import Erdos272.Core.N180000.AnalyticCore180000
public import Erdos272.Capacity.N20258.UniformCardPool20258

@[expose] public section
namespace JSP233.AnchorWindow
open StarCompletion SourceBridge208 FirstSparseCut20258 IntrinsicTriples208
open PopulationFees20258 PopulationTariff20258
open scoped Classical BigOperators
set_option autoImplicit false

/-- Each row buys either defects of nearly arithmetic sets or truncated
defects of sets whose longest progression has bounded size. -/
inductive Row
  | mark (k w : ℕ)
  | pin (a k w : ℕ)

def Row.valid : Row → Bool
  | .mark k _ => decide (k≤17)
  | .pin a _ _ => decide (a≤549)

def Row.pay (t e : ℕ) : Row → ℕ
  | .mark k w => if e≤k then w*e else 0
  | .pin a k w => if t≤a then w*min k e else 0

def Row.cost (n l r : ℕ) : Row → ℕ
  | .mark k w =>
    let a := l-1-k
    w*(price (n:=n) (tabulate (n-1) 225) (.marks l k 225 false) -
      StrideWindow.second n a k * StrideWindow.rebate n a k)
  | .pin a k w => w*(r*(r*(n+(k-1)*width a)))

def pay (rs : List Row) (t e : ℕ) := (rs.map (Row.pay t e)).sum
def cost (rs : List Row) (n l r : ℕ) := (rs.map (Row.cost n l r)).sum

private theorem one {n N m l r : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (legal : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤n) (lo : 19≤l) (pos : 2≤m)
    (up : m≤r) (sub : A⊆F) (big : ∀ S∈A,l≤S.card) (top : ∀ S∈A,S.card≤225)
    (z : Row) (ok : z.valid=true) :
    (∑ S∈A,Row.pay (MaxAPSize S) (Defect S) z)≤Row.cost n l r z := by
  classical
  cases z with
  | pin a k w =>
    have small : a≤549 := of_decide_eq_true ok
    let C := A.filter fun S => MaxAPSize S≤a
    have cap := mass (A:=C) (k:=k) legal cut ((Finset.filter_subset _ _).trans sub)
      pos up small (fun S hs => (Finset.mem_filter.mp hs).2)
    simp only [Row.pay,Row.cost,←Finset.sum_filter,←Finset.mul_sum]
    exact Nat.mul_le_mul_left w (cap.trans (Nat.mul_le_mul_left r
      (Nat.mul_le_mul_left r (Nat.add_le_add_right hi _))))
  | mark k w =>
    have limit : k≤17 := of_decide_eq_true ok
    let C := A.filter fun S => Defect S≤k
    have inside : C⊆F := (Finset.filter_subset _ _).trans sub
    have law : Legal (Ground n) C := by
      refine ⟨?_,fun S hs U hu => legal.2 S (inside hs) U (inside hu)⟩
      intro S hs x hx
      obtain ⟨left,right⟩ := (mem_ground N x).mp (legal.1 S (inside hs) hx)
      exact (mem_ground n x).mpr ⟨left,right.trans (by exact_mod_cast hi)⟩
    have paid := StrideWindow.improved (a:=l-1-k) (k:=k) (top:=225) law (by omega)
      (fun S hs => by have := big S (Finset.mem_filter.mp hs).1; omega)
      (fun S hs => top S (Finset.mem_filter.mp hs).1) (fun S hs => (Finset.mem_filter.mp hs).2)
    have eq := bill_eq (n:=n) (tabulate (n-1) 225) [(.marks l k 225 false,1)]
    simp only [PopulationFees20258.bill,PopulationTariff20258.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,one_mul,Test.cost,Bool.false_eq_true,ite_false] at eq
    simp only [Row.pay,Row.cost,←Finset.sum_filter,←Finset.mul_sum,eq]
    exact Nat.mul_le_mul_left w (Nat.le_sub_of_add_le paid)

theorem pay_bound {n N m l r : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (legal : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤n) (lo : 19≤l) (pos : 2≤m)
    (up : m≤r) (sub : A⊆F) (big : ∀ S∈A,l≤S.card) (top : ∀ S∈A,S.card≤225)
    {rs : List Row} (ok : rs.all Row.valid=true) :
    (∑ S∈A,pay rs (MaxAPSize S) (Defect S))≤cost rs n l r := by
  induction rs with
  | nil => simp [pay,cost]
  | cons z rs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨first,rest⟩ := ok
    have more := ih rest
    simp only [pay,cost,List.map_cons,List.sum_cons,Finset.sum_add_distrib] at more ⊢
    exact Nat.add_le_add (one legal cut hi lo pos up sub big top z first) more

def unit (t : ℕ) := (27*t*t-150*t)/100

theorem intrinsic {S : Finset ℤ} {t e : ℕ} (two : 2≤S.card) (top : S.card≤225)
    (core : t≤MaxAPSize S) (few : e≤Defect S) : e*unit t≤(Pool S).card := by
  by_cases low : t<6
  · have h := Nat.mul_le_mul_right t (show 27*t≤150 by omega)
    simp only [unit,Nat.sub_eq_zero_of_le h,Nat.zero_div,Nat.mul_zero,Nat.zero_le]
  have nonneg := Nat.mul_le_mul_right t (show 150≤27*t by omega)
  have paid : 100*unit t+150*t≤27*t*t := by
    have := Nat.div_mul_le_self (27*t*t-150*t) 100
    unfold unit; omega
  have bound := AnalyticCore180000.floor_small core
    ((maxAPSize_le_card S).trans (top.trans (by decide))) (by omega) paid
  exact (Nat.mul_le_mul few bound).trans (CoreUnionSource200000.actual_union_core_source two)

end JSP233.AnchorWindow
