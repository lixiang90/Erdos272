module

import PublicResults

namespace JSP233.N1264Tests
open SymmetricWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 11 12 1264 1309 := band11
example : FiniteCuts19227.Band 45 90 1264 1309 := band45

example : FiniteCuts19227.Band 21 21 1264 1309 := band21
example : FiniteCuts19227.Band 22 22 1264 1309 := band22
example : FiniteCuts19227.Band 101 105 1264 1271 := band101
example : FiniteCuts19227.Band 101 109 1308 1309 := band109

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 1264 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 1264 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 1264 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 1264 = 798532 := by
  calc
    _ = PublicResults.B 1264 := PublicResults.paper_exact_value 1264 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 1309 = 856414 := by
  calc
    _ = PublicResults.B 1309 := PublicResults.exact_value 1309 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms SymmetricMiddle.resource
#print axioms SymmetricWindow.dualBands
#print axioms PublicResults.exact_value
end JSP233.N1264Tests
