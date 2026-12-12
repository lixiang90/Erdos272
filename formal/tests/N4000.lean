module

import PublicResults

namespace JSP233.N4000Tests
open IntervalWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

example : FiniteCuts19227.Band 27 27 4000 4499 := band27
example : FiniteCuts19227.Band 32 33 4000 4499 := band32

example : IntervalWindow.discount 4000 20 1 = 316800 := by decide
example : ∃ y, 2≤y ∧ y≤8 ∧ (12-y)*5 ≤ ∑ i∈Finset.Ioc y 12, Nat.totient i :=
  IntervalRows.suffix (by decide) (by decide) (by decide)

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 4000 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 4000 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 4000 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 4000 = 7999000 := by
  calc
    _ = PublicResults.B 4000 := PublicResults.paper_exact_value 4000 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 4499 = 10119376 := by
  calc
    _ = PublicResults.B 4499 := PublicResults.exact_value 4499 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms IntervalWindow.improved
#print axioms IntervalWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N4000Tests
