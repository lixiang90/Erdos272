module

import PublicResults

namespace JSP233.N950Tests
open MarginWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 11 11 950 999 := band11
example : FiniteCuts19227.Band 51 59 950 999 := band51

example : FiniteCuts19227.Band 18 18 950 999 := band18
example : FiniteCuts19227.Band 21 21 950 999 := band21
example : FiniteCuts19227.Band 22 22 950 999 := band22
example : FiniteCuts19227.Band 19 19 950 999 := band19
example : FiniteCuts19227.Band 20 20 950 999 := band20
example : PopulationRanges20258.Win 60 950 999 := ends (.inr le_rfl)
example : PopulationRanges20258.Win 9 950 999 := ends (.inl le_rfl)

example : FiniteCuts19227.Band 10 10 950 999 := band10
example : share 10 6 = 40 := by decide
example : nextDen 15 4 = 20 := by decide

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 950 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 950 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 950 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 950 = 451013 := by
  calc
    _ = PublicResults.B 950 := PublicResults.paper_exact_value 950 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 999 = 498751 := by
  calc
    _ = PublicResults.B 999 := PublicResults.exact_value 999 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms MarginWindow.common_upper
#print axioms MarginWindow.floor_area
#print axioms MarginWindow.cost
#print axioms MarginWindow.combine
#print axioms PublicResults.exact_value
end JSP233.N950Tests
