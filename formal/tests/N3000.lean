module

import PublicResults

namespace JSP233.N3000Tests
open LatticeWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 17 20 3000 3399 := band17
example : FiniteCuts19227.Band 53 113 3000 3399 := band53

example : ∃ y, 2≤y ∧ y≤8 ∧ (12-y)*5 ≤ ∑ i∈Finset.Ioc y 12, Nat.totient i :=
  LatticeRows.suffix (by decide) (by decide) (by decide)

example : LatticeExterior.Saving 11 (21/1000) := LatticeExterior.start

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 3000 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 3000 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 3000 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 3000 = 4499250 := by
  calc
    _ = PublicResults.B 3000 := PublicResults.paper_exact_value 3000 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 3399 = 5775751 := by
  calc
    _ = PublicResults.B 3399 := PublicResults.exact_value 3399 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms LatticeWindow.joint
#print axioms LatticeWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N3000Tests
