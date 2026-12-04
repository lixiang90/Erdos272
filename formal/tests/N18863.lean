module

import PublicResults
import Erdos272.Arithmetic.N18863.LowerCutRows

namespace JSP233.N18863Tests
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option format.width 160

example : PopulationRanges20258.Segment 47 18863 18978 2001 2002 :=
  OverlapResult.population_2001_2002

example {N : ℕ} {F : Finset (Finset ℤ)} (h : 18863≤N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card≤PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (h : 18863≤N) : PublicResults.Value N=PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (h : 18863≤N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 18863=177901669 := by
  calc
    _ = PublicResults.B 18863 := PublicResults.paper_exact_value 18863 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 18978=180077498 := by
  calc
    _ = PublicResults.B 18978 := PublicResults.exact_value 18978 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms IntersectionDebit.gap47
#print axioms OverlapResult.population_2001_2002
end JSP233.N18863Tests
