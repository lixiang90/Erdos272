module

import PublicResults

namespace JSP233.N775Tests
open OffsetWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 11 11 775 799 := band11
example : FiniteCuts19227.Band 40 48 775 799 := band40

example : FiniteCuts19227.Band 18 18 775 799 := band18
example : FiniteCuts19227.Band 21 21 775 799 := band21
example : FiniteCuts19227.Band 22 22 775 799 := band22
example : FiniteCuts19227.Band 19 19 775 799 := band19
example : FiniteCuts19227.Band 20 20 775 799 := band20
example : PopulationRanges20258.Win 49 775 799 := ends (.inr le_rfl)
example : PopulationRanges20258.Win 8 775 799 := ends (.inl le_rfl)

example : FiniteCuts19227.Band 10 10 775 799 := band10
example : FiniteCuts19227.Band 9 9 775 799 := band9
example : OffsetLine.cost 18 36 = 36 := by decide
example : OffsetLine.cost 18 37 = 151 := by decide
example : OffsetLine.natural 19 = 161 := by decide
example : OffsetCharge.multiplier 3 = 193 := by decide
example : OffsetCharge.multiplier 7 = 360 := by decide
example : ledger 775 18 2 21 113 45 0 = (5085,0) := by decide
example : ∀ x : ℝ, OffsetBudget.rebate x*x ≤ 2*774-8/5*x := by
  intro x
  unfold OffsetBudget.rebate
  linarith only [sq_nonneg (x-1548/5)]

example : FiniteCuts19227.Band 29 29 775 799 := band29

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 775 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 775 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 775 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 775 = 300119 := by
  calc
    _ = PublicResults.B 775 := PublicResults.paper_exact_value 775 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 799 = 319001 := by
  calc
    _ = PublicResults.B 799 := PublicResults.exact_value 799 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms OffsetWindow.common_upper
#print axioms OffsetLine.population
#print axioms OffsetWindow.improved
#print axioms OffsetWindow.combine
#print axioms PublicResults.exact_value
end JSP233.N775Tests
