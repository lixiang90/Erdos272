module

import PublicResults

namespace JSP233.N1700Tests
open FocalWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 13 15 1700 1799 := band13
example : FiniteCuts19227.Band 45 113 1700 1799 := band45

example {c : ℕ} (pos : 1≤c) (hi : c≤1120) : PairedError.loss c≤40*(c:ℝ)/10 :=
  PairedError.broad pos hi

example {c : ℕ} (pos : 1≤c) (hi : c≤640) : CosetError.loss c≤32*(c:ℝ)/10 :=
  CosetError.narrow pos hi

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 1700 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 1700 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 1700 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 1700 = 1444575 := by
  calc
    _ = PublicResults.B 1700 := PublicResults.paper_exact_value 1700 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 1799 = 1617751 := by
  calc
    _ = PublicResults.B 1799 := PublicResults.exact_value 1799 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms FocalWindow.improved
#print axioms FocalWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N1700Tests
