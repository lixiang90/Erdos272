module

import PublicResults

namespace JSP233.N2100Tests
open ExclusiveWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 14 16 2100 2299 := band14
example : FiniteCuts19227.Band 45 113 2100 2299 := band45

example {g : ℕ} (gp : 0<g) (hi : g<2300) :
    PrimitiveWindow.total g ExclusiveWindow.price ≤ 324 :=
  ExclusiveWindow.uniform gp (by omega)

example {c : ℕ} (pos : 1≤c) (hi : c≤760) : ExclusiveError.loss c≤81*(c:ℝ)/10 :=
  ExclusiveError.narrow pos hi

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 2100 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 2100 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 2100 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 2100 = 2204475 := by
  calc
    _ = PublicResults.B 2100 := PublicResults.paper_exact_value 2100 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 2299 = 2642126 := by
  calc
    _ = PublicResults.B 2299 := PublicResults.exact_value 2299 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms ExclusiveWindow.joint
#print axioms ExclusiveWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N2100Tests
