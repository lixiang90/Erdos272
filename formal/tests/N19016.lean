module

public import PublicResults

@[expose] public section
namespace JSP233.Compressed.Compatibility

example (N : ℕ) : PublicResults.Value N=ExtremalValue45.Value N := rfl
example (N : ℕ) : PublicResults.B N=JSP233.B N := rfl

/-- Typecheck against the independently spelled public definitions of all objects. -/
theorem exact19043 (N : ℕ) (h : 19043≤N) : PublicResults.Value N=PublicResults.B N := Compressed.exact_value N h
theorem exact19227 (N : ℕ) (h : 19227≤N) : PublicResults.Value N=PublicResults.B N := Compressed.exact_value_19227 N h

theorem upper {N : ℕ} {F : Finset (Finset ℤ)} (h : 19043≤N) (hf : PublicResults.Legal (PublicResults.Ground N) F) :
    F.card≤PublicResults.B N := Compressed.upper_bound h hf

theorem optimizer (N : ℕ) (h : 19043≤N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card :=
  Compressed.optimal_family N h

/-- A missing top population or an underpriced chord invalidates the first strip. -/
example : WindowCertificate.populationOK 43 19043 19547 1807 0 [⟨1806,80,Tariffs.t0⟩]=false := by decide +kernel
example : WindowCertificate.populationOK 43 19043 19547 1807 0 [⟨1807,0,Tariffs.t0⟩]=false := by decide +kernel

theorem exact19016 (N : ℕ) (h : 19016≤N) : PublicResults.Value N=PublicResults.B N := PublicResults.exact_value N (by omega)
example {N : ℕ} {F : Finset (Finset ℤ)} (h : 19016≤N) (legal : PublicResults.Legal (PublicResults.Ground N) F) :
    F.card≤PublicResults.B N := PublicResults.upper_bound (by omega) legal
example (N : ℕ) (h : 19016≤N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card :=
  PublicResults.optimal_family N (by omega)

#print axioms exact19016
#print axioms exact19043
#print axioms exact19227
end JSP233.Compressed.Compatibility
