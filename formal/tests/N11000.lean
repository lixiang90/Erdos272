module

import PublicResults

namespace JSP233.N11000Tests
open SourceWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

example : FiniteCuts19227.Band 32 34 11000 11999 := band32
example : FiniteCuts19227.Band 51 54 11000 11999 := band51

example {S : Finset ℤ} (big : 55≤S.card) (top : S.card≤225) (short : SourceBridge208.MaxAPSize S≤25) :
    10040≤(IntrinsicTriples208.Pool S).card :=
  (show 10040≤tailFloor 55 25 by decide +kernel).trans (tail_le (by decide) big top short)

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 11000 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 11000 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 11000 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 11000 = 60497250 := by
  calc
    _ = PublicResults.B 11000 := PublicResults.paper_exact_value 11000 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 11999 = 71985001 := by
  calc
    _ = PublicResults.B 11999 := PublicResults.exact_value 11999 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms SourceWindow.tail_le
#print axioms SourceWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N11000Tests
