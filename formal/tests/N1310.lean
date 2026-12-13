module

import PublicResults

namespace JSP233.N1310Tests
open Dual1310Window
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 11 12 1310 1359 := band11
example : FiniteCuts19227.Band 45 100 1310 1359 := band45

example : FiniteCuts19227.Band 22 22 1310 1359 := band22
example : FiniteCuts19227.Band 101 109 1310 1319 := band101
example : FiniteCuts19227.Band 101 113 1356 1359 := band113

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 1310 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 1310 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 1310 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 1310 = 857723 := by
  calc
    _ = PublicResults.B 1310 := PublicResults.paper_exact_value 1310 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 1359 = 923101 := by
  calc
    _ = PublicResults.B 1359 := PublicResults.exact_value 1359 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms Dual1310Window.threshold
#print axioms Dual1310Window.dualBands
#print axioms PublicResults.exact_value
end JSP233.N1310Tests
