module

import PublicResults

namespace JSP233.N1095Tests
open CrossWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 11 12 1095 1119 := band11
example : FiniteCuts19227.Band 45 59 1095 1119 := band45

example : FiniteCuts19227.Band 21 21 1095 1119 := band21
example : FiniteCuts19227.Band 22 22 1095 1119 := band22
example : FiniteCuts19227.Band 19 19 1095 1119 := band19
example : FiniteCuts19227.Band 20 20 1095 1119 := band20
example : PopulationRanges20258.Win 60 1095 1119 := ends (.inr le_rfl)
example : PopulationRanges20258.Win 10 1095 1119 := ends (.inl le_rfl)

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 1095 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 1095 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 1095 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 1095 = 599239 := by
  calc
    _ = PublicResults.B 1095 := PublicResults.paper_exact_value 1095 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 1119 = 625801 := by
  calc
    _ = PublicResults.B 1119 := PublicResults.exact_value 1119 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms CrossWindow.common_upper
#print axioms CrossWindow.price
#print axioms CrossTriangle.resource
#print axioms CrossWindow.crossBands
#print axioms PublicResults.exact_value
end JSP233.N1095Tests
