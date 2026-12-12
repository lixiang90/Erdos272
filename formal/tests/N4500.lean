module

import PublicResults

namespace JSP233.N4500Tests
open PrimitiveWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

example : FiniteCuts19227.Band 27 27 4500 4999 := band27
example : FiniteCuts19227.Band 33 34 4500 4999 := band33

example : PrimitiveWindow.earned 30 27 1 (.mark 100 3 17) = 17 := by decide
example : PrimitiveWindow.earned 30 27 1 (.mark 100 2 17) = 0 := by decide
example : PrimitiveWindow.earned 30 27 1 (.pin 30 6 11) = 11 := by decide

example {g : ℕ} (pos : 0<g) (cap : g≤4999) : PrimitiveWindow.total g PrimitiveWindow.price ≤ 500 :=
  PrimitiveWindow.uniform pos cap

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 4500 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 4500 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 4500 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 4500 = 10123875 := by
  calc
    _ = PublicResults.B 4500 := PublicResults.paper_exact_value 4500 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 4999 = 12493751 := by
  calc
    _ = PublicResults.B 4999 := PublicResults.exact_value 4999 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms PrimitiveWindow.pair_mass
#print axioms PrimitiveWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N4500Tests
