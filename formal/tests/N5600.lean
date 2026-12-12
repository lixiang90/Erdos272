module

import PublicResults

namespace JSP233.N5600Tests
open GridWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

example : FiniteCuts19227.Band 27 27 5600 5999 := band27
example : FiniteCuts19227.Band 33 33 5600 5999 := band33

example : GridWindow.earned 30 27 1 (.mark 100 3 17) = 17 := by decide
example : GridWindow.earned 30 27 1 (.mark 100 2 17) = 0 := by decide
example : GridWindow.earned 30 27 1 (.pin 30 6 11) = 11 := by decide

example : GridWindow.width 60=712 := by decide
example {N : ℕ} {x y : ℤ} (xy : x<y) (sep : (y-x).toNat<N) (hi : N≤6000) :
    (PublicResults.Ground N ∩ WeightWindow.region x y 60).card ≤ 712 :=
  GridWindow.certified xy sep hi GridWindow.cost60

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 5600 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 5600 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 5600 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 5600 = 15678600 := by
  calc
    _ = PublicResults.B 5600 := PublicResults.paper_exact_value 5600 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 5999 = 17992501 := by
  calc
    _ = PublicResults.B 5999 := PublicResults.exact_value 5999 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms GridWindow.region_cost
#print axioms GridWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N5600Tests
