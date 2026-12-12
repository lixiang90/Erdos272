module

import PublicResults

namespace JSP233.N1900Tests
open PairedWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 13 15 1900 1999 := band13
example : FiniteCuts19227.Band 45 113 1900 1999 := band45

example {c : ℕ} (pos : 1≤c) (hi : c≤1120) : PairedError.loss c≤40*(c:ℝ)/10 :=
  PairedError.broad pos hi

example {c : ℕ} (pos : 1≤c) (hi : c≤700) : PairedError.loss c≤35*(c:ℝ)/10 :=
  PairedError.narrow pos hi

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 1900 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 1900 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 1900 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 1900 = 1804525 := by
  calc
    _ = PublicResults.B 1900 := PublicResults.paper_exact_value 1900 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 1999 = 1997501 := by
  calc
    _ = PublicResults.B 1999 := PublicResults.exact_value 1999 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms PairedWindow.joint
#print axioms PairedWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N1900Tests
