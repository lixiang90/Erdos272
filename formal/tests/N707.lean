module

import PublicResults

namespace JSP233.N707Tests
open PrefixWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : ShortPanel.latest.reserve 5 = 318 := by decide
example : FlankPanel.latest.reserve 5 = 374 := by decide
example : ShortPanel.latest.ceiling = 720 := by decide
example : PrefixCost.ordinary 709 16 16 = 184263 := by decide
example : PrefixCost.crossed 709 17 15 13 = 152610 := by decide
example : FiniteCuts19227.Band 18 18 707 709 := band18
example : FiniteCuts19227.Band 16 16 707 709 := band16
example : FiniteCuts19227.Band 17 17 707 709 := band17
example : FiniteCuts19227.Band 40 48 707 709 := band40
example : PopulationRanges20258.Win 8 707 709 := ends (.inl le_rfl)
example : PopulationRanges20258.Win 49 707 709 := ends (.inr le_rfl)
example : (∑ d∈Finset.Ioc 6 11, ProgressionLengths20258.tail (708/d) 60) = 1609 := by decide +kernel

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 707 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 707 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 707 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 707 = 249748 := by
  calc
    _ = PublicResults.B 707 := PublicResults.paper_exact_value 707 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 708 = 250455 := by
  calc
    _ = PublicResults.B 708 := PublicResults.exact_value 708 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 709 = 251164 := by
  calc
    _ = PublicResults.B 709 := PublicResults.exact_value 709 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 710 = 251873 := by
  calc
    _ = PublicResults.B 710 := PublicResults.exact_value 710 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms PrefixMass.double
#print axioms PrefixCost.simple
#print axioms PrefixCost.cross
#print axioms PrefixWindow.intermediate
#print axioms PrefixWindow.common_upper
#print axioms PrefixWindow.no_common_upper
#print axioms PublicResults.exact_value
end JSP233.N707Tests
