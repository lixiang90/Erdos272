module

import PublicResults

namespace JSP233.N1600Tests
open SpikeWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 12 14 1600 1699 := band12
example : FiniteCuts19227.Band 45 113 1600 1699 := band45

example : FiniteCuts19227.Band 24 24 1600 1699 := band24
example : SpikeMass.bonus 5 24 = 278 := by decide +kernel
example : SpikeMass.bonus 6 25 = 359 := by decide +kernel

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 1600 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 1600 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 1600 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 1600 = 1279600 := by
  calc
    _ = PublicResults.B 1600 := PublicResults.paper_exact_value 1600 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 1699 = 1442876 := by
  calc
    _ = PublicResults.B 1699 := PublicResults.exact_value 1699 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms SpikeMass.mass
#print axioms SpikeWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N1600Tests
