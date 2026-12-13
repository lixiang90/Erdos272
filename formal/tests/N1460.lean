module

import PublicResults

namespace JSP233.N1460Tests
open RectangleWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 12 13 1460 1499 := band12
example : FiniteCuts19227.Band 45 113 1460 1499 := band45

example : FiniteCuts19227.Band 24 24 1460 1499 := band24

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 1460 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 1460 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 1460 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 1460 = 1065435 := by
  calc
    _ = PublicResults.B 1460 := PublicResults.paper_exact_value 1460 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 1499 = 1123126 := by
  calc
    _ = PublicResults.B 1499 := PublicResults.exact_value 1499 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms RectangleTail.actual_AP_total
#print axioms RectangleWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N1460Tests
