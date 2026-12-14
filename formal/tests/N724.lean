module

import PublicResults

namespace JSP233.N724Tests
open FlankWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 11 11 724 735 := band11
example : FiniteCuts19227.Band 40 48 724 735 := band40

example : FiniteCuts19227.Band 18 18 724 735 := band18
example : FiniteCuts19227.Band 21 21 724 735 := band21
example : FiniteCuts19227.Band 22 22 724 735 := band22
example : FiniteCuts19227.Band 19 19 724 735 := band19
example : FiniteCuts19227.Band 20 20 724 735 := band20
example : PopulationRanges20258.Win 49 724 735 := ends (.inr le_rfl)
example : PopulationRanges20258.Win 8 724 735 := ends (.inl le_rfl)

example : FiniteCuts19227.Band 10 10 724 735 := band10
example : FiniteCuts19227.Band 9 9 724 735 := band9
example : FiniteCuts19227.Band 16 16 724 735 := band16
example : TwoMarksFloor.value 13 6 = 288 := by decide +kernel
example : TwoMarksFloor.value 12 5 = 225 := by decide +kernel
example : TwoMarksFloor.value 15 9 = 603 := by decide +kernel
example : TwoMarksFloor.value 16 9 = 603 := by decide +kernel

example (l b : ℝ) : FlankSquare.edge (85758209/153679680) l b = 103*(l+b)/100+8 := by
  norm_num [FlankSquare.edge,FlankSquare.border,FlankSquare.fixed]
  ring

example : FiniteCuts19227.Band 29 29 724 735 := band29

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 724 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 724 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 724 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 724 = 261907 := by
  calc
    _ = PublicResults.B 724 := PublicResults.paper_exact_value 724 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 735 = 269929 := by
  calc
    _ = PublicResults.B 735 := PublicResults.exact_value 735 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms FlankWindow.common_upper
#print axioms FlankTrace.distinct
#print axioms FlankSquare.charge
#print axioms FlankWindow.combine
#print axioms PublicResults.exact_value
end JSP233.N724Tests
