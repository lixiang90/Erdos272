module

import PublicResults

namespace JSP233.N1000Tests
open VisibleWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 11 12 1000 1049 := band11
example : FiniteCuts19227.Band 51 59 1000 1049 := band51

example : FiniteCuts19227.Band 18 18 1000 1049 := band18
example : FiniteCuts19227.Band 21 21 1000 1049 := band21
example : FiniteCuts19227.Band 22 22 1000 1049 := band22
example : FiniteCuts19227.Band 19 19 1000 1049 := band19
example : FiniteCuts19227.Band 20 20 1000 1049 := band20
example : PopulationRanges20258.Win 60 1000 1049 := ends (.inr le_rfl)
example : PopulationRanges20258.Win 10 1000 1049 := ends (.inl le_rfl)

example : VisibleProfile.bonus 313 314 = 7/12*313 := by norm_num [VisibleProfile.bonus]
example : VisibleProfile.bonus 313 315 = 0 := by norm_num [VisibleProfile.bonus]

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 1000 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 1000 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 1000 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 1000 = 499750 := by
  calc
    _ = PublicResults.B 1000 := PublicResults.paper_exact_value 1000 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 1049 = 549939 := by
  calc
    _ = PublicResults.B 1049 := PublicResults.exact_value 1049 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms VisibleWindow.common_upper
#print axioms VisibleWindow.dense_crooked
#print axioms VisibleTriangle.resource
#print axioms VisibleWindow.combine
#print axioms PublicResults.exact_value
end JSP233.N1000Tests
