module

import PublicResults

namespace JSP233.N7500Tests
open WeightWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

example : FiniteCuts19227.Band 26 26 7500 7999 := band26
example : FiniteCuts19227.Band 38 39 7500 7999 := band38

example : WeightWindow.width 60 = 1143 := by decide
example : WeightWindow.count 60 6 = 38 := by decide

example {x y : ℤ} {N : ℕ} (xy : x<y) (gap : (y-x).toNat<N) (cap : N≤8000) :
    (PublicResults.Ground N ∩ WeightWindow.region x y 60).card ≤ 1143 :=
  (WeightWindow.region_cost xy gap cap 60).trans (by decide)

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 7500 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 7500 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 7500 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 7500 = 28123125 := by
  calc
    _ = PublicResults.B 7500 := PublicResults.paper_exact_value 7500 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 7999 = 31990001 := by
  calc
    _ = PublicResults.B 7999 := PublicResults.exact_value 7999 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms WeightWindow.region_cost
#print axioms WeightWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N7500Tests
