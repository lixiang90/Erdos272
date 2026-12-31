module

import PublicResults

namespace JSP233.N699Tests
open CenterWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : CenterFill.slots 13 = 90 := by decide
example : CenterFill.gap 99 13 = 90 := by decide
example : CenterFill.gap 63 13 = 0 := by decide
example : CenterBands.remainder 699 17 17 14 true = 11014 := by decide +kernel
example : (∑ d∈ResidueCapacity20258.steps,CenterFill.refund 698 13 1284 744 d) = 122310 := by decide +kernel
example : CenterFill.grid 699 13 1284 744 + 6000000*122310 =
    Width1360Window.grid 699 13 1284 744 := by decide +kernel
example : FiniteCuts19227.Band 18 18 699 703 := band18
example : FiniteCuts19227.Band 16 16 699 703 := band16
example : FiniteCuts19227.Band 17 17 699 703 := band17
example : FiniteCuts19227.Band 40 48 699 703 := band40
example : PopulationRanges20258.Win 8 699 703 := ends (.inl le_rfl)
example : PopulationRanges20258.Win 49 699 703 := ends (.inr le_rfl)
example : (∑ d∈Finset.Ioc 6 11, ProgressionLengths20258.tail (702/d) 59) = 1641 := by decide +kernel

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 699 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 699 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 699 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 699 = 244126 := by
  calc
    _ = PublicResults.B 699 := PublicResults.paper_exact_value 699 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 700 = 244825 := by
  calc
    _ = PublicResults.B 700 := PublicResults.exact_value 700 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 701 = 245526 := by
  calc
    _ = PublicResults.B 701 := PublicResults.exact_value 701 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 702 = 246227 := by
  calc
    _ = PublicResults.B 702 := PublicResults.exact_value 702 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 703 = 246929 := by
  calc
    _ = PublicResults.B 703 := PublicResults.exact_value 703 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 704 = 247632 := by
  calc
    _ = PublicResults.B 704 := PublicResults.exact_value 704 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms CenterFill.triangle
#print axioms CenterFill.frame
#print axioms CenterFill.charge
#print axioms CenterBands.slices
#print axioms CenterWindow.common_upper
#print axioms CenterWindow.no_common_upper
#print axioms PublicResults.exact_value
end JSP233.N699Tests
