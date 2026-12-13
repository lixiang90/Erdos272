module

import PublicResults

namespace JSP233.N850Tests
open ChainWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 11 11 850 899 := band11
example : FiniteCuts19227.Band 42 48 850 899 := band42

example : FiniteCuts19227.Band 18 18 850 899 := band18
example : FiniteCuts19227.Band 21 21 850 899 := band21
example : FiniteCuts19227.Band 22 22 850 899 := band22
example : FiniteCuts19227.Band 19 19 850 899 := band19
example : FiniteCuts19227.Band 20 20 850 899 := band20
example : PopulationRanges20258.Win 49 850 899 := ends (.inr le_rfl)
example : PopulationRanges20258.Win 9 850 899 := ends (.inl le_rfl)

example : FiniteCuts19227.Band 10 10 850 899 := band10
example : ChainCost.room 180 6 2 = 10 := by decide
example : ChainCost.room 420 2 2 = 1 := by decide

example : ReachPanel.bonus ChainPanel.latest 5 18=78 := by decide
example : ChainCost.nonprim 6=3 := by decide
example : FiniteCuts19227.Band 29 29 850 899 := band29

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 850 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 850 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 850 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 850 = 361038 := by
  calc
    _ = PublicResults.B 850 := PublicResults.paper_exact_value 850 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 899 = 403876 := by
  calc
    _ = PublicResults.B 899 := PublicResults.exact_value 899 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms ChainWindow.common_upper
#print axioms ChainCost.uniform
#print axioms ChainTrace.occupied
#print axioms ChainTrace.unique_fault
#print axioms PublicResults.exact_value
end JSP233.N850Tests
