module

import PublicResults
import Erdos272.Counting.N18730.Intersection50

namespace JSP233.N18730Tests
set_option format.width 160

example : PopulationRanges20258.Segment 50 18817 18817 2099 2122 := IntersectionWindow.population18817

example : 2100*(18817-2)-40*(50 : ℕ).choose 2 = 39462500 ∧
    39462500+30185 = 2099*(18817-2) := by decide +kernel

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 18730 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 18730 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 18730 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 18730 = 175401768 := by
  calc
    _ = PublicResults.B 18730 := PublicResults.paper_exact_value 18730 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 18817 = 177035041 := by
  calc
    _ = PublicResults.B 18817 := PublicResults.exact_value 18817 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms IntersectionWindow.gap50
#print axioms IntersectionWindow.population18817
#print axioms PublicResults.exact_value
end JSP233.N18730Tests
