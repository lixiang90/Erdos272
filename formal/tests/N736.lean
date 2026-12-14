module

import PublicResults

namespace JSP233.N736Tests
open TwoMarksWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 11 11 736 749 := band11
example : FiniteCuts19227.Band 40 48 736 749 := band40

example : FiniteCuts19227.Band 18 18 736 749 := band18
example : FiniteCuts19227.Band 21 21 736 749 := band21
example : FiniteCuts19227.Band 22 22 736 749 := band22
example : FiniteCuts19227.Band 19 19 736 749 := band19
example : FiniteCuts19227.Band 20 20 736 749 := band20
example : PopulationRanges20258.Win 49 736 749 := ends (.inr le_rfl)
example : PopulationRanges20258.Win 8 736 749 := ends (.inl le_rfl)

example : FiniteCuts19227.Band 10 10 736 749 := band10
example : FiniteCuts19227.Band 9 9 736 749 := band9
example : FiniteCuts19227.Band 16 16 736 749 := band16
example : TwoMarksFloor.value 13 6 = 288 := by decide +kernel
example : TwoMarksFloor.value 12 5 = 225 := by decide +kernel
example : TwoMarksFloor.value 15 9 = 603 := by decide +kernel
example : TwoMarksFloor.value 16 9 = 603 := by decide +kernel

example (l b : ℝ) : TwoMarksSquare.edge (85758209/153679680) l b = 103*(l+b)/100+8 := by
  norm_num [TwoMarksSquare.edge,TwoMarksSquare.border,TwoMarksSquare.fixed]
  ring

example : FiniteCuts19227.Band 29 29 736 749 := band29

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 736 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 736 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 736 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 736 = 270664 := by
  calc
    _ = PublicResults.B 736 := PublicResults.paper_exact_value 736 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 749 = 280314 := by
  calc
    _ = PublicResults.B 749 := PublicResults.exact_value 749 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms TwoMarksWindow.common_upper
#print axioms TwoMarksSieve.source
#print axioms TwoMarksSquare.charge
#print axioms TwoMarksWindow.combine
#print axioms PublicResults.exact_value
end JSP233.N736Tests
