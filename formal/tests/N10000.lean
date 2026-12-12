module

import PublicResults

namespace JSP233.N10000Tests
open SpacingWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

example : FiniteCuts19227.Band 30 32 10000 10999 := band30
example : FiniteCuts19227.Band 42 44 10000 10999 := band42

example {x y : ℤ} {N : ℕ} (xy : x<y) (gap : (y-x).toNat<N) (cap : N≤11000) :
    (PublicResults.Ground N ∩ DivisorWindow.region x y 60).card≤1330 :=
  (region_cost xy gap cap 60).trans (by decide +kernel)

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 10000 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 10000 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 10000 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 10000 = 49997500 := by
  calc
    _ = PublicResults.B 10000 := PublicResults.paper_exact_value 10000 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 10999 = 60486251 := by
  calc
    _ = PublicResults.B 10999 := PublicResults.exact_value 10999 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms SpacingWindow.region_cost
#print axioms SpacingWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N10000Tests
