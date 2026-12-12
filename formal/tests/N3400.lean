module

import PublicResults

namespace JSP233.N3400Tests
open CoverWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3400000

example : FiniteCuts19227.Band 18 21 3400 3999 := band18
example : FiniteCuts19227.Band 51 113 3400 3999 := band51

example : CoverWindow.credit 20 1 40 = 15 := by decide
example : ∃ y, 2≤y ∧ y≤8 ∧ (12-y)*4 ≤ ∑ i∈Finset.Ioc y 12, Nat.totient i :=
  CoverRows.suffix (by decide) (by decide) (by decide)

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 3400 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 3400 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 3400 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 3400 = 5779150 := by
  calc
    _ = PublicResults.B 3400 := PublicResults.paper_exact_value 3400 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 3999 = 7995001 := by
  calc
    _ = PublicResults.B 3999 := PublicResults.exact_value 3999 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms CoverWindow.area
#print axioms CoverWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N3400Tests
