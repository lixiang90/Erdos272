module

import PublicResults

namespace JSP233.N800Tests
open TransferWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 11 11 800 849 := band11
example : FiniteCuts19227.Band 40 48 800 849 := band40

example : FiniteCuts19227.Band 18 18 800 849 := band18
example : FiniteCuts19227.Band 21 21 800 849 := band21
example : FiniteCuts19227.Band 22 22 800 849 := band22
example : FiniteCuts19227.Band 19 19 800 849 := band19
example : FiniteCuts19227.Band 20 20 800 849 := band20
example : PopulationRanges20258.Win 49 800 849 := ends (.inr le_rfl)
example : PopulationRanges20258.Win 9 800 849 := ends (.inl le_rfl)

example : FiniteCuts19227.Band 10 10 800 849 := band10
example : shift 7 35 7 = 0 := by decide
example : shift 7 35 8 = 70 := by decide
example : shift 7 35 14 = 70 := by decide
example : shift 7 35 15 = 35 := by decide
example : TransferCharge.multiplier 3 = 178 := by decide
example : 100*(TransferLeft.labels 680).card ≤ 320*680+1500 :=
  TransferLeft.label_count le_rfl

example : FiniteCuts19227.Band 29 29 800 849 := band29

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 800 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 800 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 800 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 800 = 319800 := by
  calc
    _ = PublicResults.B 800 := PublicResults.paper_exact_value 800 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 849 = 360189 := by
  calc
    _ = PublicResults.B 849 := PublicResults.exact_value 849 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms TransferWindow.common_upper
#print axioms TransferLeft.bound
#print axioms TransferWindow.improved
#print axioms TransferWindow.combine
#print axioms PublicResults.exact_value
end JSP233.N800Tests
