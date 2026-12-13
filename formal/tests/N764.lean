module

import PublicResults

namespace JSP233.N764Tests
open BalanceWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 11 11 764 774 := band11
example : FiniteCuts19227.Band 40 48 764 774 := band40

example : FiniteCuts19227.Band 18 18 764 774 := band18
example : FiniteCuts19227.Band 21 21 764 774 := band21
example : FiniteCuts19227.Band 22 22 764 774 := band22
example : FiniteCuts19227.Band 19 19 764 774 := band19
example : FiniteCuts19227.Band 20 20 764 774 := band20
example : PopulationRanges20258.Win 49 764 774 := ends (.inr le_rfl)
example : PopulationRanges20258.Win 8 764 774 := ends (.inl le_rfl)

example : FiniteCuts19227.Band 10 10 764 774 := band10
example : FiniteCuts19227.Band 9 9 764 774 := band9
example : BalanceFloor.one 19 = 108 := by decide
example : BalanceFloor.one 106 = BalanceFloor.one 85 := by decide
example : BalanceFloor.value 19 1 ≥ BalanceFloor.one 19 := by simp [BalanceFloor.value]
example : BalanceFloor.value 18 2 = 2*RowSieve.unit 18 := by simp [BalanceFloor.value]
example (l b : ℝ) : BalanceSquare.edge (85758209/153679680) l b = 103*(l+b)/100+8 := by
  norm_num [BalanceSquare.edge,BalanceSquare.border,BalanceSquare.fixed]
  ring

example : FiniteCuts19227.Band 29 29 764 774 := band29

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 764 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 764 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 764 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 764 = 291657 := by
  calc
    _ = PublicResults.B 764 := PublicResults.paper_exact_value 764 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 774 = 299345 := by
  calc
    _ = PublicResults.B 774 := PublicResults.exact_value 774 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms BalanceWindow.common_upper
#print axioms BalanceFloor.intrinsic
#print axioms BalanceSquare.charge
#print axioms BalanceWindow.combine
#print axioms PublicResults.exact_value
end JSP233.N764Tests
