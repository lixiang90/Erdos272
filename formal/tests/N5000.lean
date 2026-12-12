module

import PublicResults

namespace JSP233.N5000Tests
open EdgeWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

example : FiniteCuts19227.Band 27 27 5000 5599 := band27
example : FiniteCuts19227.Band 33 34 5000 5599 := band33

example : EdgeWindow.earned 30 27 1 (.mark 100 3 17) = 17 := by decide
example : EdgeWindow.earned 30 27 1 (.mark 100 2 17) = 0 := by decide
example : EdgeWindow.earned 30 27 1 (.pin 30 6 11) = 11 := by decide

example {g : ℕ} (pos : 0<g) (cap : g≤5599) : EdgeWindow.cost g 1 2 ≤ 356 :=
  EdgeWindow.uniform pos cap

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 5000 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 5000 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 5000 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 5000 = 12498750 := by
  calc
    _ = PublicResults.B 5000 := PublicResults.paper_exact_value 5000 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 5599 = 15673001 := by
  calc
    _ = PublicResults.B 5599 := PublicResults.exact_value 5599 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms EdgeWindow.pair_mass
#print axioms EdgeWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N5000Tests
