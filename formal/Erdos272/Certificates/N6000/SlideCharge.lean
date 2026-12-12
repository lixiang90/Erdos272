module

public import Erdos272.Certificates.N6500.RowBands
public import Erdos272.Counting.N6000.SlideMarks
public import Erdos272.Counting.N6000.SlideMass

@[expose] public section
namespace JSP233.SlideWindow
open StarCompletion SourceBridge208 FirstSparseCut20258 IntrinsicTriples208
open PopulationFees20258 PopulationTariff20258
open scoped Classical BigOperators
set_option autoImplicit false

open RowWindow (Row)

/-- A short member still earns a mark whenever the actual core already
has the required length. The estimate for long members is unchanged. -/
def earned (l t e : ℕ) : Row → ℕ
  | .mark a k w => if t≤a ∧ e≤k ∧ l≤t+k then w*e else 0
  | .pin a k w => if t≤a then w*min k e else 0

def pay (rs : List Row) (l t e : ℕ) := (rs.map (earned l t e)).sum

theorem same {l t e : ℕ} (large : l≤t+e) (rs : List Row) :
    pay rs l t e = RowWindow.pay rs t e := by
  unfold pay RowWindow.pay
  congr 1
  apply List.map_congr_left
  intro z _
  cases z with
  | pin => rfl
  | mark a k w =>
    have eq : (t≤a ∧ e≤k ∧ l≤t+k) ↔ (t≤a ∧ e≤k) := by omega
    simp only [earned,Row.pay,eq]

def unit (n : ℕ) : Row → ℕ
  | .mark .. => 0
  | .pin a k w => w*(n+(k-1)*TripleWindow.width a)

def fixed (n l : ℕ) : Row → ℕ
  | .mark a k w => RowWindow.price n l 0 (.mark a k w)
  | .pin .. => 0

def rate (rs : List Row) (n : ℕ) := (rs.map (unit n)).sum
def bill (rs : List Row) (n l : ℕ) := (rs.map (fixed n l)).sum

private theorem one {n N m l r v : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {T V : Finset ℤ}
    (small : N≤8000) (legal : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤n) (lo : 19≤l) (up : m≤r) (sub : A⊆F) (mem : V∈F) (two : 2≤V.card) (sz : V.card≤v) (top : ∀ S∈A,S.card≤225)
    (z : Row) (ok : z.valid=true) :
    (∑ S∈A,earned l (MaxAPSize S) (Defect S) z)≤fixed n l z+(v*(r-1)+1)*unit n z := by
  classical
  cases z with
  | pin a k w =>
    let C := A.filter fun S => MaxAPSize S≤a
    have cap := SlideWindow.mass (A:=C) (k:=k) legal cut ((Finset.filter_subset _ _).trans sub)
      mem two sz up small (fun S hs => (Finset.mem_filter.mp hs).2)
    simp only [earned,fixed,unit,zero_add,←Finset.sum_filter,←Finset.mul_sum]
    rw [Nat.mul_left_comm (v*(r-1)+1) w]
    exact Nat.mul_le_mul_left w (cap.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hi _)))
  | mark a k w =>
    have limit : k≤17 := of_decide_eq_true ok
    let C := A.filter fun S => MaxAPSize S≤a ∧ Defect S≤k ∧ l≤MaxAPSize S+k
    have inside : C⊆F := (Finset.filter_subset _ _).trans sub
    have law : Legal (Ground n) C := by
      refine ⟨?_,fun S hs U hu => legal.2 S (inside hs) U (inside hu)⟩
      intro S hs x hx
      obtain ⟨left,right⟩ := (mem_ground N x).mp (legal.1 S (inside hs) hx)
      exact (mem_ground n x).mpr ⟨left,right.trans (by exact_mod_cast hi)⟩
    have paid := SlideWindow.improved (a:=l-1-k) (k:=k) (top:=min 225 (a+k)) law (by omega)
      (fun S hs => by have := (Finset.mem_filter.mp hs).2.2.2; omega)
      (fun S hs => by
        obtain ⟨m,short,few,_⟩ := Finset.mem_filter.mp hs
        have h := top S m
        unfold Defect at few
        omega) (fun S hs => (Finset.mem_filter.mp hs).2.2.1)
    have eq := bill_eq (n:=n) (tabulate (n-1) 225) [(.marks l k (min 225 (a+k)) false,1)]
    simp only [PopulationFees20258.bill,PopulationTariff20258.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,one_mul,Test.cost,Bool.false_eq_true,ite_false] at eq
    simp only [earned,fixed,unit,Nat.mul_zero,Nat.add_zero,RowWindow.price,←Finset.sum_filter,←Finset.mul_sum,eq]
    exact Nat.mul_le_mul_left w (Nat.le_sub_of_add_le (Nat.le_sub_of_add_le (by rw [Nat.add_right_comm]; exact paid)))

theorem pay_bound {n N m l r v : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {T V : Finset ℤ}
    (small : N≤8000) (legal : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤n) (lo : 19≤l) (up : m≤r) (sub : A⊆F) (mem : V∈F) (two : 2≤V.card) (sz : V.card≤v) (top : ∀ S∈A,S.card≤225)
    {rs : List Row} (ok : rs.all Row.valid=true) :
    (∑ S∈A,pay rs l (MaxAPSize S) (Defect S))≤bill rs n l+(v*(r-1)+1)*rate rs n := by
  induction rs with
  | nil => simp [pay,bill,rate]
  | cons z rs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨first,rest⟩ := ok
    have more := ih rest
    simp only [pay,bill,rate,List.map_cons,List.sum_cons,Finset.sum_add_distrib] at more ⊢
    have firstCost := one small legal cut hi lo up sub mem two sz top z first
    rw [Nat.mul_add]
    omega

end JSP233.SlideWindow
