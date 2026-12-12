module

import PublicResults

namespace JSP233.N2600Tests
open FrontierWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 16 19 2600 2999 := band16
example : FiniteCuts19227.Band 44 113 2600 2999 := band44

example : ∃ y, 2≤y ∧ y≤15 ∧ (16-y)*8 ≤ ∑ i∈Finset.Ioc y 16, Nat.totient i :=
  FrontierRows.suffix (by decide) (by decide) (by decide)

example : FrontierHeight.Fits (1/4) (37/1000) (293/50) 18 := by norm_num [FrontierHeight.Fits]

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 2600 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 2600 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 2600 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 2600 = 3379350 := by
  calc
    _ = PublicResults.B 2600 := PublicResults.paper_exact_value 2600 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 2999 = 4496251 := by
  calc
    _ = PublicResults.B 2999 := PublicResults.exact_value 2999 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms FrontierWindow.joint
#print axioms FrontierWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N2600Tests
