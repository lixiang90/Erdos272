module

public import Erdos272.Counting.N10000.SpacingMass
public import Erdos272.Certificates.N18000.AnchorCertificate

@[expose] public section
namespace JSP233.SpacingWindow
open StarCompletion SourceBridge208 FirstSparseCut20258 IntrinsicTriples208
open AnchorWindow
open scoped Classical BigOperators
set_option autoImplicit false

def price (n l r : ℕ) (z : Row) : ℕ :=
  match z with
  | .mark _ _ => Row.cost n l r z
  | .pin a k w => w*(r*(r*(n+(k-1)*SpacingWindow.width a)))

def bill (rs : List Row) (n l r : ℕ) := (rs.map (price n l r)).sum

private theorem one {n N m l r : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (small : N≤11000) (legal : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤n) (lo : 19≤l) (pos : 2≤m)
    (up : m≤r) (sub : A⊆F) (big : ∀ S∈A,l≤S.card) (top : ∀ S∈A,S.card≤225)
    (z : Row) (ok : z.valid=true) :
    (∑ S∈A,Row.pay (MaxAPSize S) (Defect S) z)≤price n l r z := by
  classical
  cases z with
  | pin a k w =>
    let C := A.filter fun S => MaxAPSize S≤a
    have cap := mass (A:=C) (k:=k) legal cut ((Finset.filter_subset _ _).trans sub)
      pos up small (fun S hs => (Finset.mem_filter.mp hs).2)
    simp only [Row.pay,price,←Finset.sum_filter,←Finset.mul_sum]
    exact Nat.mul_le_mul_left w (cap.trans (Nat.mul_le_mul_left r
      (Nat.mul_le_mul_left r (Nat.add_le_add_right hi _))))
  | mark k w =>
    have old := AnchorWindow.pay_bound (rs:=[.mark k w]) legal cut hi lo pos up sub big top
      (by simpa using ok)
    simpa only [pay,cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,price] using old

theorem pay_bound {n N m l r : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (small : N≤11000) (legal : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤n) (lo : 19≤l) (pos : 2≤m)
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

end JSP233.SpacingWindow
