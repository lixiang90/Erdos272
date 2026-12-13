module

import PublicResults

namespace JSP233.N1200Tests
open DescentWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 11 12 1200 1263 := band11
example : FiniteCuts19227.Band 45 90 1200 1263 := band45

example : FiniteCuts19227.Band 21 21 1200 1263 := band21
example : FiniteCuts19227.Band 22 22 1200 1263 := band22
example : FiniteCuts19227.Band 101 101 1212 1223 := band101
example : FiniteCuts19227.Band 101 105 1260 1263 := band105

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 1200 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 1200 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 1200 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 1200 = 719700 := by
  calc
    _ = PublicResults.B 1200 := PublicResults.paper_exact_value 1200 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 1263 = 797269 := by
  calc
    _ = PublicResults.B 1263 := PublicResults.exact_value 1263 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms DescentTriangle.resource
#print axioms DescentWindow.dualBands
#print axioms PublicResults.exact_value
end JSP233.N1200Tests
