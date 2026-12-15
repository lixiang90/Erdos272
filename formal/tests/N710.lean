module

import PublicResults

namespace JSP233.N710Tests
open ShortWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : ShortPanel.latest.reserve 5 = 318 := by decide
example : FlankPanel.latest.reserve 5 = 374 := by decide
example : ShortPanel.latest.ceiling = 720 := by decide
example : (ShortCost.peaks.map Prod.snd).sum = 91 := by decide
example : 136 + 2 * (25+36+2+17+17) = 330 := by decide
example : 136 + 2 * (25+36+1+15+14) = 318 := by decide
example : ShortCost.bill 720 168 ≤ 60 := ShortCost.uniform (by decide) (by decide)
example : ShortCost.bill 720 180 ≤ 74 := ShortCost.uniform (by decide) (by decide)
example : ShortCost.bill 720 240 ≤ 73 := ShortCost.uniform (by decide) (by decide)
example : ShortCost.bill 720 360 ≤ 59 := ShortCost.uniform (by decide) (by decide)
example : FiniteCuts19227.Band 16 16 710 711 := band16
example : FiniteCuts19227.Band 17 17 710 711 := band17
example : FiniteCuts19227.Band 40 48 710 711 := band40
example : PopulationRanges20258.Win 8 710 711 := ends (.inl le_rfl)
example : PopulationRanges20258.Win 49 710 711 := ends (.inr le_rfl)
example : (∑ d∈Finset.Ioc 6 11, ProgressionLengths20258.tail (710/d) 60) = 1621 := by decide +kernel

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 710 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 710 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 710 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 710 = 251873 := by
  calc
    _ = PublicResults.B 710 := PublicResults.paper_exact_value 710 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 711 = 252583 := by
  calc
    _ = PublicResults.B 711 := PublicResults.exact_value 711 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 712 = 253294 := by
  calc
    _ = PublicResults.B 712 := PublicResults.exact_value 712 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms ShortCost.uniform
#print axioms ShortPanel.second_five
#print axioms ShortPanel.sharp_five
#print axioms ShortWindow.common_upper
#print axioms ShortWindow.no_common_upper
#print axioms PublicResults.exact_value
end JSP233.N710Tests
