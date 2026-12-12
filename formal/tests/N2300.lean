module

import PublicResults

namespace JSP233.N2300Tests
open ClippedWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

example : FiniteCuts19227.Band 15 17 2300 2599 := band15
example : FiniteCuts19227.Band 45 113 2300 2599 := band45

example (m : ℕ) (lo : 6≤m) (hi : m≤720896) :
    2*6+2+m+(2+2-1)*(m-6) ≤ ClippedLoss.phi 2+ClippedLoss.phi m+
      (CoprimeDensity52.coprimeRectangle 6 2).card :=
  ClippedLoss.room (by decide) (by decide) (by decide) lo hi (by decide)

example : FrontierHeight.Fits (1/4) (37/1000) (293/50) 18 := by norm_num [FrontierHeight.Fits]

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 2300 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 2300 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 2300 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 2300 = 2644425 := by
  calc
    _ = PublicResults.B 2300 := PublicResults.paper_exact_value 2300 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 2599 = 3376751 := by
  calc
    _ = PublicResults.B 2599 := PublicResults.exact_value 2599 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms ClippedWindow.joint
#print axioms ClippedWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N2300Tests
