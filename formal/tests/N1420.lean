module

import PublicResults

namespace JSP233.N1420Tests
open FusionWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 11 12 1420 1459 := band11
example : FiniteCuts19227.Band 45 100 1420 1459 := band45

example : FiniteCuts19227.Band 20 20 1420 1459 := band20
example : FiniteCuts19227.Band 101 119 1420 1439 := band101
example : FiniteCuts19227.Band 101 121 1440 1459 := bandWide

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 1420 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 1420 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 1420 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 1420 = 1007845 := by
  calc
    _ = PublicResults.B 1420 := PublicResults.paper_exact_value 1420 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 1459 = 1063976 := by
  calc
    _ = PublicResults.B 1459 := PublicResults.exact_value 1459 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms FusionBoundary.charge
#print axioms FusionWindow.bands
#print axioms PublicResults.exact_value
end JSP233.N1420Tests
