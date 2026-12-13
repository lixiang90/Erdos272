module

import PublicResults

namespace JSP233.N1500Tests
open MinimumWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 12 14 1500 1599 := band12
example : FiniteCuts19227.Band 45 113 1500 1599 := band45

example : FiniteCuts19227.Band 24 24 1500 1599 := band24
example : MinimumDivisor.check 900 = true := by decide +kernel
example : MinimumDivisor.check 1599 = true := by decide +kernel

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 1500 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 1500 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 1500 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 1500 = 1124625 := by
  calc
    _ = PublicResults.B 1500 := PublicResults.paper_exact_value 1500 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 1599 = 1278001 := by
  calc
    _ = PublicResults.B 1599 := PublicResults.exact_value 1599 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms MinimumDivisor.window
#print axioms MinimumWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N1500Tests
