module

public import Erdos272.Certificates.N4500.PrimitivePoint
public import Erdos272.Counting.N4000.IntervalMarks
public import Erdos272.Certificates.N4000.IntervalUpper

@[expose] public section
namespace JSP233.IntervalWindow
open PrimitiveWindow (earned pay unit rate bonus)
open StarCompletion SourceBridge208 FirstSparseCut20258 IntrinsicTriples208
open PopulationFees20258 PopulationTariff20258
open scoped Classical BigOperators
set_option autoImplicit false

open RowWindow (Row)

def fixed (n l : ℕ) : Row → ℕ
  | .mark a k w =>
    let u := l-1-k
    w*(PopulationFees20258.price (n:=n) (tabulate (n-1) 225) (.marks l k (min 225 (a+k)) false) -
      StrideWindow.second n u k * StrideWindow.rebate n u k - discount n u k)
  | .pin .. => 0

def marked (rs : List Row) (n l : ℕ) := (rs.map (fixed n l)).sum

def bill (rs : List Row) (n l : ℕ) := max (marked rs n l) (PrimitiveWindow.bill rs n l-470000000)

private theorem one {n N m l r v : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {T V : Finset ℤ}
    (long : Long F) (small : N≤5000) (legal : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤n) (lo : 19≤l) (up : m≤r) (sub : A⊆F) (mem : V∈F) (two : 2≤V.card) (sz : V.card≤v) (top : ∀ S∈A,S.card≤225)
    (z : Row) (ok : z.valid=true) :
    (∑ S∈A,earned l (MaxAPSize S) (Defect S) z)≤fixed n l z+(v*(r-1)+1)*unit n z := by
  classical
  cases z with
  | pin a k w =>
    let C := A.filter fun S => MaxAPSize S≤a
    have cap := PrimitiveWindow.mass (A:=C) (k:=k) legal cut ((Finset.filter_subset _ _).trans sub)
      mem two sz up small (fun S hs => (Finset.mem_filter.mp hs).2)
    simp only [earned,fixed,unit,zero_add,←Finset.sum_filter,←Finset.mul_sum]
    rw [Nat.mul_left_comm (v*(r-1)+1) w]
    exact Nat.mul_le_mul_left w (cap.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hi _)))
  | mark a k w =>
    have limit : k≤17 := of_decide_eq_true ok
    let C := A.filter fun S => MaxAPSize S≤a ∧ Defect S≤k ∧ l≤MaxAPSize S+k
    have inside : C⊆F := (Finset.filter_subset _ _).trans sub
    have law : Legal (Ground n) F := by
      refine ⟨?_,legal.2⟩
      intro S hs x hx
      obtain ⟨left,right⟩ := (mem_ground N x).mp (legal.1 S hs hx)
      exact (mem_ground n x).mpr ⟨left,right.trans (by exact_mod_cast hi)⟩
    obtain ⟨I,hiI,len,seg⟩ := long
    have paid := improved (a:=l-1-k) (k:=k) (top:=min 225 (a+k)) law hiI len seg inside (by omega)
      (fun S hs => by have := (Finset.mem_filter.mp hs).2.2.2; omega)
      (fun S hs => by
        obtain ⟨m,short,few,_⟩ := Finset.mem_filter.mp hs
        have h := top S m
        unfold Defect at few
        omega) (fun S hs => (Finset.mem_filter.mp hs).2.2.1)
    have eq := bill_eq (n:=n) (tabulate (n-1) 225) [(.marks l k (min 225 (a+k)) false,1)]
    simp only [PopulationFees20258.bill,PopulationTariff20258.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,one_mul,Test.cost,Bool.false_eq_true,ite_false] at eq
    simp only [earned,fixed,unit,Nat.mul_zero,Nat.add_zero,←Finset.sum_filter,←Finset.mul_sum,eq]
    exact Nat.mul_le_mul_left w (Nat.le_sub_of_add_le (Nat.le_sub_of_add_le (by rw [Nat.add_right_comm]; exact paid)))

private theorem long_bound {n N m l r v : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {T V : Finset ℤ}
    (long : Long F) (small : N≤5000) (legal : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤n) (lo : 19≤l) (up : m≤r) (sub : A⊆F) (mem : V∈F) (two : 2≤V.card) (sz : V.card≤v) (top : ∀ S∈A,S.card≤225)
    {rs : List Row} (ok : rs.all Row.valid=true) :
    (∑ S∈A,pay rs l (MaxAPSize S) (Defect S))≤marked rs n l+(v*(r-1)+1)*rate rs n := by
  induction rs with
  | nil => simp [pay,marked,rate]
  | cons z rs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨first,rest⟩ := ok
    have more := ih rest
    simp only [pay,marked,rate,List.map_cons,List.sum_cons,Finset.sum_add_distrib] at more ⊢
    have firstCost := one long small legal cut hi lo up sub mem two sz top z first
    rw [Nat.mul_add]
    omega

theorem pay_bound {n N m l r v : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {T V : Finset ℤ}
    (small : N≤5000) (legal : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤n) (lo : 19≤l) (up : m≤r) (sub : A⊆F) (mem : V∈F) (two : 2≤V.card) (sz : V.card≤v) (top : ∀ S∈A,S.card≤225)
    {rs : List Row} (ok : rs.all Row.valid=true) :
    (∑ S∈A,pay rs l (MaxAPSize S) (Defect S))≤bill rs n l+(v*(r-1)+1)*rate rs n + award F := by
  by_cases long : Long F
  · apply (long_bound long small legal cut hi lo up sub mem two sz top ok).trans
    have := le_max_left (marked rs n l) (PrimitiveWindow.bill rs n l-470000000)
    unfold bill
    omega
  · apply (PrimitiveWindow.pay_bound small legal cut hi lo up sub mem two sz top ok).trans
    rw [award,ite_eq_right long,bill]
    omega

#print axioms pay_bound
end JSP233.IntervalWindow
