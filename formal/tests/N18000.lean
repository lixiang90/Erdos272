module

import PublicResults

namespace JSP233.N18000Tests
open AnchorWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

example : FiniteCuts19227.Band 65 70 18000 18647 := band65

example : width 40 = 1421 ∧ width 60 = 3257 ∧ width 90 = 7367 := by decide +kernel

example : 18000+(10-1)*width 40 = 30789 := by decide +kernel

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 18000 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 18000 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 18000 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 18000 = 161995500 := by
  calc
    _ = PublicResults.B 18000 := PublicResults.paper_exact_value 18000 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 18647 = 173850643 := by
  calc
    _ = PublicResults.B 18647 := PublicResults.exact_value 18647 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms AnchorWindow.pair_mass
#print axioms AnchorWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N18000Tests
