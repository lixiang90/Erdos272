module

import PublicResults

namespace JSP233.N750Tests
open SpanWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 11 11 750 763 := band11
example : FiniteCuts19227.Band 40 48 750 763 := band40

example : FiniteCuts19227.Band 18 18 750 763 := band18
example : FiniteCuts19227.Band 21 21 750 763 := band21
example : FiniteCuts19227.Band 22 22 750 763 := band22
example : FiniteCuts19227.Band 19 19 750 763 := band19
example : FiniteCuts19227.Band 20 20 750 763 := band20
example : PopulationRanges20258.Win 49 750 763 := ends (.inr le_rfl)
example : PopulationRanges20258.Win 8 750 763 := ends (.inl le_rfl)

example : FiniteCuts19227.Band 10 10 750 763 := band10
example : FiniteCuts19227.Band 9 9 750 763 := band9
example : radius 751 14 4=9 := by decide
example : cutoff 751 14 4=318 := by decide
example : cutoff 751 13 5=0 := by decide
example : radius 751 13 5=6 := by decide
example : SpanArea.trim 318 317=0 := by decide
example : SpanArea.trim 318 318=318 := by decide

example (l b : ℝ) : SpanSquare.edge (85758209/153679680) l b = 103*(l+b)/100+8 := by
  norm_num [SpanSquare.edge,SpanSquare.border,SpanSquare.fixed]
  ring

example : FiniteCuts19227.Band 29 29 750 763 := band29

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 750 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 750 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 750 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 750 = 281063 := by
  calc
    _ = PublicResults.B 750 := PublicResults.paper_exact_value 750 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 763 = 290894 := by
  calc
    _ = PublicResults.B 763 := PublicResults.exact_value 763 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms SpanWindow.common_upper
#print axioms SpanArea.floor_area
#print axioms SpanSquare.charge
#print axioms SpanWindow.combine
#print axioms PublicResults.exact_value
end JSP233.N750Tests
