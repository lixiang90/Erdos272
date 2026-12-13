module

import PublicResults

namespace JSP233.N1360Tests
open Width1360Window
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 11 12 1360 1419 := band11
example : FiniteCuts19227.Band 45 100 1360 1419 := band45

example : FiniteCuts19227.Band 20 20 1360 1419 := band20
example : FiniteCuts19227.Band 101 113 1360 1367 := band101
example : FiniteCuts19227.Band 101 118 1416 1419 := band118

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 1360 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 1360 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 1360 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 1360 = 924460 := by
  calc
    _ = PublicResults.B 1360 := PublicResults.paper_exact_value 1360 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 1419 = 1006426 := by
  calc
    _ = PublicResults.B 1419 := PublicResults.exact_value 1419 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms Width1360Window.upper
#print axioms Width1360Window.bands
#print axioms PublicResults.exact_value
end JSP233.N1360Tests
