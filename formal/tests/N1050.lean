module

import PublicResults

namespace JSP233.N1050Tests
open CrowdedWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 11 12 1050 1094 := band11
example : FiniteCuts19227.Band 45 59 1050 1094 := band45

example : FiniteCuts19227.Band 18 18 1050 1094 := band18
example : FiniteCuts19227.Band 21 21 1050 1094 := band21
example : FiniteCuts19227.Band 22 22 1050 1094 := band22
example : FiniteCuts19227.Band 19 19 1050 1094 := band19
example : FiniteCuts19227.Band 20 20 1050 1094 := band20
example : PopulationRanges20258.Win 60 1050 1094 := ends (.inr le_rfl)
example : PopulationRanges20258.Win 10 1050 1094 := ends (.inl le_rfl)

example : CrowdedMass.reserve 4=260 ∧ CrowdedMass.reserve 5=324 ∧
    CrowdedMass.reserve 6=400 := by decide +kernel

example : CrowdedMoment.weight 96=3969 := by decide +kernel

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 1050 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 1050 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 1050 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 1050 = 550988 := by
  calc
    _ = PublicResults.B 1050 := PublicResults.paper_exact_value 1050 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 1094 = 598145 := by
  calc
    _ = PublicResults.B 1094 := PublicResults.exact_value 1094 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms CrowdedWindow.common_upper
#print axioms CrowdedWindow.price
#print axioms CrowdedTriangle.resource
#print axioms CrowdedWindow.combine
#print axioms PublicResults.exact_value
end JSP233.N1050Tests
