module

import PublicResults

namespace JSP233.N704Tests
open OutsideWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : PrefixBands.debit 706 18 18 16 17 false = 199171 := by decide +kernel
example : OutsideBands.debit 706 18 18 16 17 false = 197633 := by decide +kernel
example : OutsideBands.debit 706 18 18 14 15 true = 152760 := by decide +kernel
example : FiniteCuts19227.Band 18 18 704 706 := band18
example : FiniteCuts19227.Band 16 16 704 706 := band16
example : FiniteCuts19227.Band 17 17 704 706 := band17
example : FiniteCuts19227.Band 40 48 704 706 := band40
example : PopulationRanges20258.Win 8 704 706 := ends (.inl le_rfl)
example : PopulationRanges20258.Win 49 704 706 := ends (.inr le_rfl)
example : (∑ d∈Finset.Ioc 6 11, ProgressionLengths20258.tail (705/d) 59) = 1677 := by decide +kernel

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 704 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 704 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 704 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 704 = 247632 := by
  calc
    _ = PublicResults.B 704 := PublicResults.paper_exact_value 704 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 705 = 248337 := by
  calc
    _ = PublicResults.B 705 := PublicResults.exact_value 705 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 706 = 249042 := by
  calc
    _ = PublicResults.B 706 := PublicResults.exact_value 706 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 707 = 249748 := by
  calc
    _ = PublicResults.B 707 := PublicResults.exact_value 707 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms OutsideHit.outside
#print axioms OutsideHit.triples
#print axioms OutsideAvoiders.actual_omitted
#print axioms OutsideTailBound.step_count
#print axioms OutsideWindow.common_upper
#print axioms OutsideWindow.no_common_upper
#print axioms PublicResults.exact_value
end JSP233.N704Tests
