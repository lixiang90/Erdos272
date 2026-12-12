module

import PublicResults

namespace JSP233.N9000Tests
open EndpointWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

example : FiniteCuts19227.Band 29 30 9000 9999 := band29
example : FiniteCuts19227.Band 39 41 9000 9999 := band39

example (N : ℕ) (hi : N<10000) : HarmonicAbel29.Harmonic N ≤ 493/50 :=
  EndpointProfile.harmonic N hi

example {N c L : ℕ} {G : Finset (Finset ℤ)} (law : PublicResults.Legal (PublicResults.Ground N) G)
    (lt : c<L) (hit : ∀ S∈APPrepare49.HighCut G (c:ℤ) (L:ℤ), (c:ℤ)∈S) :
    ((APPrepare49.HighCut G (c:ℤ) (L:ℤ)).card:ℝ) ≤ (L:ℝ)*(13/12+((L:ℝ)-c)/4) :=
  EndpointProfile.high law lt hit

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 9000 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 9000 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 9000 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 9000 = 40497750 := by
  calc
    _ = PublicResults.B 9000 := PublicResults.paper_exact_value 9000 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 9999 = 49987501 := by
  calc
    _ = PublicResults.B 9999 := PublicResults.exact_value 9999 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms EndpointProfile.high
#print axioms EndpointWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N9000Tests
