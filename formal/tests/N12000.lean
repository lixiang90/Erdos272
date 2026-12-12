module

import PublicResults

namespace JSP233.N12000Tests
open PowerWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

example : FiniteCuts19227.Band 33 36 12000 12999 := band33
example : FiniteCuts19227.Band 51 53 12000 12999 := band51

example {x y : ℤ} {N : ℕ} (xy : x<y) (gap : (y-x).toNat<N) (cap : N≤13000) :
    (PublicResults.Ground N ∩ DivisorWindow.region x y 60).card≤1755 :=
  (region_cost xy gap cap 60).trans (by decide +kernel)

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 12000 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 12000 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 12000 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 12000 = 71997000 := by
  calc
    _ = PublicResults.B 12000 := PublicResults.paper_exact_value 12000 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 12999 = 84483751 := by
  calc
    _ = PublicResults.B 12999 := PublicResults.exact_value 12999 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms PowerWindow.mass
#print axioms PowerWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N12000Tests
