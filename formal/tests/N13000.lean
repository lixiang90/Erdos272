module

import PublicResults

namespace JSP233.N13000Tests
open DivisorWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

example : FiniteCuts19227.Band 35 38 13000 13905 := band35
example : FiniteCuts19227.Band 53 55 13000 13905 := band53

example {x y : ℤ} {N : ℕ} (xy : x<y) (gap : (y-x).toNat<N) (cap : N≤25410) :
    (PublicResults.Ground N ∩ region x y 60).card≤2198 :=
  (region_cost xy gap cap 60).trans (by decide +kernel)

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 13000 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 13000 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 13000 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 13000 = 84496750 := by
  calc
    _ = PublicResults.B 13000 := PublicResults.paper_exact_value 13000 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 13905 = 96671037 := by
  calc
    _ = PublicResults.B 13905 := PublicResults.exact_value 13905 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms DivisorWindow.mass
#print axioms DivisorWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N13000Tests
