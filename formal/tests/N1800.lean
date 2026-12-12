module

import PublicResults

namespace JSP233.N1800Tests
open CosetWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 13 15 1800 1899 := band13
example : FiniteCuts19227.Band 45 113 1800 1899 := band45

example {c : ℕ} (pos : 1≤c) (hi : c≤1120) : PairedError.loss c≤40*(c:ℝ)/10 :=
  PairedError.broad pos hi

example {c : ℕ} (pos : 1≤c) (hi : c≤640) : CosetError.loss c≤32*(c:ℝ)/10 :=
  CosetError.narrow pos hi

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 1800 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 1800 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 1800 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 1800 = 1619550 := by
  calc
    _ = PublicResults.B 1800 := PublicResults.paper_exact_value 1800 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 1899 = 1802626 := by
  calc
    _ = PublicResults.B 1899 := PublicResults.exact_value 1899 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms CosetWindow.improved
#print axioms CosetWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N1800Tests
