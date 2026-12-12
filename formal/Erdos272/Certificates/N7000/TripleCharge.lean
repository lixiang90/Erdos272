module

public import Erdos272.Certificates.N10000.SpacingBands
public import Erdos272.Counting.N7000.TripleBudget
public import Erdos272.Counting.N7000.TripleMass

@[expose] public section
namespace JSP233.TripleWindow
open StarCompletion SourceBridge208 FirstSparseCut20258 IntrinsicTriples208
open PopulationFees20258 PopulationTariff20258
open scoped Classical BigOperators
set_option autoImplicit false

/-- A mark row only needs cores up to its own cutoff. In that row the
bound on the size of the entire member is the cutoff plus its allowed defect. -/
inductive Row
  | mark (a k w : ℕ)
  | pin (a k w : ℕ)

def Row.valid : Row → Bool
  | .mark _ k _ => decide (k≤17)
  | .pin a _ _ => decide (a≤549)

def Row.pay (t e : ℕ) : Row → ℕ
  | .mark a k w => if t≤a ∧ e≤k then w*e else 0
  | .pin a k w => if t≤a then w*min k e else 0

def price (n l r : ℕ) : Row → ℕ
  | .mark a k w =>
    let top := min 225 (a+k)
    let a := l-1-k
    w*(PopulationFees20258.price (n:=n) (tabulate (n-1) 225) (.marks l k top false) -
      StrideWindow.second n a k * StrideWindow.rebate n a k - TripleWindow.saving n a k top)
  | .pin a k w => w*(r*(r*(n+(k-1)*TripleWindow.width a)))

def pay (rs : List Row) (t e : ℕ) := (rs.map (Row.pay t e)).sum
def bill (rs : List Row) (n l r : ℕ) := (rs.map (price n l r)).sum

private theorem one {n N m l r : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (small : N≤8000) (legal : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤n) (lo : 19≤l) (pos : 2≤m)
    (up : m≤r) (sub : A⊆F) (big : ∀ S∈A,l≤S.card) (top : ∀ S∈A,S.card≤225)
    (z : Row) (ok : z.valid=true) :
    (∑ S∈A,Row.pay (MaxAPSize S) (Defect S) z)≤price n l r z := by
  classical
  cases z with
  | pin a k w =>
    let C := A.filter fun S => MaxAPSize S≤a
    have cap := TripleWindow.mass (A:=C) (k:=k) legal cut ((Finset.filter_subset _ _).trans sub)
      pos up small (fun S hs => (Finset.mem_filter.mp hs).2)
    simp only [Row.pay,price,←Finset.sum_filter,←Finset.mul_sum]
    exact Nat.mul_le_mul_left w (cap.trans (Nat.mul_le_mul_left r
      (Nat.mul_le_mul_left r (Nat.add_le_add_right hi _))))
  | mark a k w =>
    have limit : k≤17 := of_decide_eq_true ok
    let C := A.filter fun S => MaxAPSize S≤a ∧ Defect S≤k
    have inside : C⊆F := (Finset.filter_subset _ _).trans sub
    have law : Legal (Ground n) C := by
      refine ⟨?_,fun S hs U hu => legal.2 S (inside hs) U (inside hu)⟩
      intro S hs x hx
      obtain ⟨left,right⟩ := (mem_ground N x).mp (legal.1 S (inside hs) hx)
      exact (mem_ground n x).mpr ⟨left,right.trans (by exact_mod_cast hi)⟩
    have paid := TripleWindow.improved (a:=l-1-k) (k:=k) (top:=min 225 (a+k)) law (by omega)
      (fun S hs => by have := big S (Finset.mem_filter.mp hs).1; omega)
      (fun S hs => by
        obtain ⟨m,short,few⟩ := Finset.mem_filter.mp hs
        have h := top S m
        unfold Defect at few
        omega) (fun S hs => (Finset.mem_filter.mp hs).2.2)
    have eq := bill_eq (n:=n) (tabulate (n-1) 225) [(.marks l k (min 225 (a+k)) false,1)]
    simp only [PopulationFees20258.bill,PopulationTariff20258.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,one_mul,Test.cost,Bool.false_eq_true,ite_false] at eq
    simp only [Row.pay,price,←Finset.sum_filter,←Finset.mul_sum,eq]
    exact Nat.mul_le_mul_left w (Nat.le_sub_of_add_le (Nat.le_sub_of_add_le (by rw [Nat.add_right_comm]; exact paid)))

theorem pay_bound {n N m l r : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (small : N≤8000) (legal : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤n) (lo : 19≤l) (pos : 2≤m)
    (up : m≤r) (sub : A⊆F) (big : ∀ S∈A,l≤S.card) (top : ∀ S∈A,S.card≤225)
    {rs : List Row} (ok : rs.all Row.valid=true) :
    (∑ S∈A,pay rs (MaxAPSize S) (Defect S))≤bill rs n l r := by
  induction rs with
  | nil => simp [pay,bill]
  | cons z rs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨first,rest⟩ := ok
    have more := ih rest
    simp only [pay,bill,List.map_cons,List.sum_cons,Finset.sum_add_distrib] at more ⊢
    exact Nat.add_le_add (one small legal cut hi lo pos up sub big top z first) more

end JSP233.TripleWindow
