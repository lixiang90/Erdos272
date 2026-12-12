module

public import Erdos272.Global.N18648.Global18648
public import Erdos272.Retention.N18000.LowerCommon
public import Erdos272.Arithmetic.N18000.SmallAnchors
public import Erdos272.Arithmetic.N18000.WideAnchors
public import Erdos272.Arithmetic.N18000.Outside

@[expose] public section
namespace JSP233.AnchorWindow
open StarCompletion DenseDeletion40 FirstSparseCut20258 PopulationRanges20258
set_option autoImplicit false

/-- The common-root recovery and all first empty-kernel cuts on the original ground. -/
theorem upper_bound {N : ℕ} {F : Finset (Finset ℤ)} (lo : 18000 ≤ N)
    (legal : Legal (Ground N) F) : F.card ≤ B N := by
  by_cases known : 18648 ≤ N
  · exact StrideWindow.upper_bound known legal
  by_cases commonRoot : ∃ c ∈ Ground N, ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S
  · exact common_upper lo (by omega) legal commonRoot
  by_contra! counter
  obtain ⟨m,c,T,cut⟩ := FiniteCuts19227.first (by omega) legal counter commonRoot
  apply (not_le_of_gt counter)
  by_cases small : m ≤ 40
  · exact tiny small lo (by omega) legal cut
  by_cases to43 : m ≤ 43
  · exact band41 m (by omega) to43 lo (by omega) legal cut
  by_cases to47 : m ≤ 47
  · exact band44 m (by omega) to47 lo (by omega) legal cut
  by_cases to51 : m ≤ 51
  · exact band48 m (by omega) to51 lo (by omega) legal cut
  by_cases to55 : m ≤ 55
  · exact band52 m (by omega) to55 lo (by omega) legal cut
  by_cases to59 : m ≤ 59
  · exact band56 m (by omega) to59 lo (by omega) legal cut
  by_cases to64 : m ≤ 64
  · exact band60 m (by omega) to64 lo (by omega) legal cut
  by_cases to70 : m ≤ 70
  · exact band65 m (by omega) to70 lo (by omega) legal cut
  by_cases to76 : m ≤ 76
  · exact band71 m (by omega) to76 lo (by omega) legal cut
  by_cases last : m ≤ 237
  · exact bandB m (by omega) last lo (by omega) legal cut
  exact bandC lo (by omega) legal cut (by omega)

theorem exact_value (N : ℕ) (lo : 18000 ≤ N) : ExtremalValue45.Value N = B N :=
  (ExtremalValue45.exact_value_iff_actual_upper N (by omega)).mpr (fun _ legal => upper_bound lo legal)

theorem optimal_family (N : ℕ) (lo : 18000 ≤ N) : ∃ F : Finset (Finset ℤ),
    Legal (Ground N) F ∧ F.card=B N ∧ ∀ G, Legal (Ground N) G → G.card≤F.card := by
  obtain ⟨F,legal,card⟩ := Construction45.szabo_lower_construction N (by omega)
  exact ⟨F,legal,card,fun G h => (upper_bound lo h).trans card.ge⟩

#print axioms upper_bound
#print axioms exact_value
#print axioms optimal_family
end JSP233.AnchorWindow
