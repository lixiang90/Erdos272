module

import PublicResults

namespace JSP233.N18979Tests

example {N : ℕ} {F : Finset (Finset ℤ)} (h : 18979≤N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card≤PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (h : 18979≤N) : PublicResults.Value N=PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (h : 18979≤N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 18979=180096476 := by
  calc
    _ = PublicResults.B 18979 := PublicResults.paper_exact_value 18979 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

/-- A cut of size 45 gives 45 possible roots for the larger tariff. -/
example : RootedLayer.copies 45 46=45 := by decide
example : RootedLayer.Gate 45 46 1939 := by decide
example : ¬RootedLayer.Gate 45 46 1938 := by decide

end JSP233.N18979Tests
