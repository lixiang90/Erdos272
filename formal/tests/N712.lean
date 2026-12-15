module

import PublicResults

namespace JSP233.N712Tests
open GapCoreWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 11 11 712 723 := band11
example : FiniteCuts19227.Band 40 48 712 723 := band40

example : FiniteCuts19227.Band 18 18 712 723 := band18
example : FiniteCuts19227.Band 21 21 712 723 := band21
example : FiniteCuts19227.Band 22 22 712 723 := band22
example : FiniteCuts19227.Band 19 19 712 723 := band19
example : FiniteCuts19227.Band 20 20 712 723 := band20
example : PopulationRanges20258.Win 49 712 723 := ends (.inr le_rfl)
example : PopulationRanges20258.Win 8 712 723 := ends (.inl le_rfl)

example : FiniteCuts19227.Band 10 10 712 723 := band10
example : FiniteCuts19227.Band 9 9 712 723 := band9
example : FiniteCuts19227.Band 16 16 712 723 := band16
-- Compare the old and new guarantees for a core of size 13 with four exterior points.
example : TwoMarksFloor.value 13 4 = 184 := by decide +kernel
example : GapCore.away 13 4 = 50 := by decide +kernel
example : [1, 2, 3, 4].map (GapCore.near 13) = [50, 53, 49, 50] := by decide +kernel
example : GapCore.value 13 4 = 212 := by decide +kernel
example : GapCore.price 12 4 = 188 := by decide +kernel
example : GapCore.price 15 5 = 340 := by decide +kernel
example : GapCore.price 16 5 = 385 := by decide +kernel
example : GapCore.price 18 5 = 500 := by decide +kernel
example : GapCore.price 19 5 = 540 := by decide +kernel

example : FiniteCuts19227.Band 17 17 712 723 := band17
example : (∑ d∈Finset.Ioc 6 11, ProgressionLengths20258.tail (722/d) 60) = 1829 := by decide +kernel

example (l b : ℝ) : GapCoreSquare.edge (85758209/153679680) l b = 103*(l+b)/100+8 := by
  norm_num [GapCoreSquare.edge,GapCoreSquare.border,GapCoreSquare.fixed]
  ring

example : FiniteCuts19227.Band 29 29 712 723 := band29

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 712 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 712 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 712 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 712 = 253294 := by
  calc
    _ = PublicResults.B 712 := PublicResults.paper_exact_value 712 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 713 = 254007 := by
  calc
    _ = PublicResults.B 713 := PublicResults.exact_value 713 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 723 = 261184 := by
  calc
    _ = PublicResults.B 723 := PublicResults.exact_value 723 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

-- Check the junction with the previous window through this theorem as well.
example : PublicResults.Value 724 = 261907 := by
  calc
    _ = PublicResults.B 724 := PublicResults.exact_value 724 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms GapCoreWindow.common_upper
#print axioms GapCore.source
#print axioms GapCoreSquare.charge
#print axioms GapCoreWindow.combine
#print axioms PublicResults.exact_value
end JSP233.N712Tests
