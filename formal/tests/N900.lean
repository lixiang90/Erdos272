module

import PublicResults

namespace JSP233.N900Tests
open ReachWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 11 11 900 949 := band11
example : FiniteCuts19227.Band 42 51 900 949 := band42

example : FiniteCuts19227.Band 18 18 900 949 := band18
example : FiniteCuts19227.Band 21 21 900 949 := band21
example : FiniteCuts19227.Band 22 22 900 949 := band22
example : FiniteCuts19227.Band 19 19 900 949 := band19
example : FiniteCuts19227.Band 20 20 900 949 := band20
example : PopulationRanges20258.Win 52 900 949 := ends (.inr le_rfl)
example : PopulationRanges20258.Win 9 900 949 := ends (.inl le_rfl)

example : FiniteCuts19227.Band 10 10 900 949 := band10
example : ReachCost.room 180 6 = 12 := by decide
example : ReachCost.room 420 2 = 1 := by decide

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 900 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 900 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 900 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 900 = 404775 := by
  calc
    _ = PublicResults.B 900 := PublicResults.paper_exact_value 900 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 949 = 450064 := by
  calc
    _ = PublicResults.B 949 := PublicResults.exact_value 949 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms ReachWindow.common_upper
#print axioms ReachCost.uniform
#print axioms ReachTrace.occupied
#print axioms ReachWindow.combine
#print axioms PublicResults.exact_value
end JSP233.N900Tests
