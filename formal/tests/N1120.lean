module

import PublicResults

namespace JSP233.N1120Tests
open JointWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 11 12 1120 1159 := band11
example : FiniteCuts19227.Band 45 59 1120 1159 := band45

example : FiniteCuts19227.Band 21 21 1120 1159 := band21
example : FiniteCuts19227.Band 22 22 1120 1159 := band22
example : FiniteCuts19227.Band 60 96 1120 1159 := band60

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 1120 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 1120 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 1120 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 1120 = 626920 := by
  calc
    _ = PublicResults.B 1120 := PublicResults.paper_exact_value 1120 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 1159 = 671351 := by
  calc
    _ = PublicResults.B 1159 := PublicResults.exact_value 1159 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms JointEven.exterior
#print axioms JointWindow.price
#print axioms JointTriangle.resource
#print axioms JointWindow.jointBands
#print axioms PublicResults.exact_value
end JSP233.N1120Tests
