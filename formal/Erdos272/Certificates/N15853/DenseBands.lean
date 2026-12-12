module

public import Erdos272.Certificates.N18000.AnchorCertificate

@[expose] public section
namespace JSP233.DenseWindow
open AnchorWindow PopulationBands20258 PopulationRanges20258
set_option autoImplicit false

def tests (rs : List Row) (l r h b : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (b<a)
  | a, n::ns => decide (AffineWindow.Valid (block a n l r 0 0 h)
      0 ((r-1)*r+1) l h (cost rs n l r)) && tests rs l r h b (n+1) ns

/-- All grounds use the same pointwise estimate. Only the aggregate
cost and the chord endpoints are checked at the indicated subdivisions. -/
theorem bands {l r a b h : ℕ} (rs : List Row) (bs ns : List ℕ)
    (low : 19≤l) (tall : h≤UniformNumeric84364.value 226) (ok : rs.all Row.valid=true)
    (checks : grid rs l h 2 bs=true) (fees : tests rs l r h b a ns=true) :
    FiniteCuts19227.Band l r a b := by
  induction ns generalizing a with
  | nil =>
    have empty : b<a := of_decide_eq_true fees
    intro m ml mr N F c T lo hi
    omega
  | cons n ns ih =>
    simp only [tests,Bool.and_eq_true,decide_eq_true_eq] at fees
    intro m ml mr
    exact join_ground (certify rs bs low tall ok checks fees.1 m ml mr) (ih fees.2 m ml mr)

end JSP233.DenseWindow
