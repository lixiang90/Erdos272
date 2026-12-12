module

import PublicResults

namespace JSP233.N2000Tests
open SplitWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 14 16 2000 2099 := band14
example : FiniteCuts19227.Band 45 113 2000 2099 := band45

example {c : ℕ} (pos : 1≤c) (hi : c≤1120) : SplitError.loss c≤60*(c:ℝ)/10 :=
  SplitError.broad pos hi

example {c : ℕ} (pos : 1≤c) (hi : c≤700) : SplitError.loss c≤52*(c:ℝ)/10 :=
  SplitError.narrow pos hi

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 2000 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 2000 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 2000 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 2000 = 1999500 := by
  calc
    _ = PublicResults.B 2000 := PublicResults.paper_exact_value 2000 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 2099 = 2202376 := by
  calc
    _ = PublicResults.B 2099 := PublicResults.exact_value 2099 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms SplitWindow.joint
#print axioms SplitWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N2000Tests
