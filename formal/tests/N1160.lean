module

import PublicResults

namespace JSP233.N1160Tests
open TwinWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 11 12 1160 1199 := band11
example : FiniteCuts19227.Band 45 88 1160 1199 := band45

example : FiniteCuts19227.Band 21 21 1160 1199 := band21
example : FiniteCuts19227.Band 22 22 1160 1199 := band22
example : FiniteCuts19227.Band 98 98 1176 1199 := band98
example : FiniteCuts19227.Band 99 99 1188 1199 := band99

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 1160 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 1160 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 1160 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 1160 = 672510 := by
  calc
    _ = PublicResults.B 1160 := PublicResults.paper_exact_value 1160 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 1199 = 718501 := by
  calc
    _ = PublicResults.B 1199 := PublicResults.exact_value 1199 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms TwinBlocks.pivot
#print axioms TwinLine.shared_mark
#print axioms TwinTriangle.resource
#print axioms TwinWindow.dualBands
#print axioms PublicResults.exact_value
end JSP233.N1160Tests
