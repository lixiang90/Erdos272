module

public import Erdos272.Counting.N18730.Small42
public import Erdos272.Global.N19016.CompressedResult
public import Erdos272.Arithmetic.N18730.RowsLower
public import Erdos272.Arithmetic.N18730.RowsCut49
public import Erdos272.Arithmetic.N18730.RowsCut50
public import Erdos272.Arithmetic.N18730.RowsCenter
public import Erdos272.Arithmetic.N18730.RowsCut53
public import Erdos272.Arithmetic.N18730.RowsUpper
public import Erdos272.Arithmetic.N18730.LargeBands

@[expose] public section
namespace JSP233.IntersectionWindow
open StarCompletion DenseDeletion40 FirstSparseCut20258 PopulationRanges20258
set_option autoImplicit false

private theorem middle {m : ℕ} (lo : 43 ≤ m) (hi : m ≤ 65) : Win m 18730 19042 := by
  interval_cases m
  exacts [cut43,cut44,cut45,cut46,cut47,cut48,cut49,cut50,cut51,cut52,cut53,cut54,
    cut55,cut56,cut57,cut58,cut59,cut60,cut61,cut62,cut63,cut64,cut65]

/-- The bound counts the original family, including any members lost in retention. -/
theorem upper_bound {N : ℕ} {F : Finset (Finset ℤ)} (lo : 18730 ≤ N)
    (legal : Legal (Ground N) F) : F.card ≤ B N := by
  by_cases high : 19043 ≤ N
  · exact Compressed.upper_bound high legal
  by_cases common : ∃ c ∈ Ground N, ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S
  · exact Compressed.common_upper (by omega) (by omega) legal common
  by_contra! counter
  obtain ⟨m,c,T,cut⟩ := FiniteCuts19227.first (by omega) legal counter common
  apply (not_le_of_gt counter)
  by_cases small : m ≤ 42
  · apply small42 lo legal
    intro x hx
    obtain ⟨S,mem,miss,sz⟩ := cut.crooked x hx
    exact ⟨S,mem,miss,sz.trans small⟩
  by_cases mid : m ≤ 65
  · exact middle (by omega) mid lo (by omega) legal cut
  by_cases medium : m ≤ 76
  · exact bandA m (by omega) medium lo (by omega) legal cut
  by_cases last : m ≤ 237
  · exact bandB m (by omega) last lo (by omega) legal cut
  have sparse := cut.sparse
  exact bandC m (by omega) (by omega) lo (by omega) legal cut

theorem exact_value (N : ℕ) (lo : 18730 ≤ N) : ExtremalValue45.Value N = B N :=
  (ExtremalValue45.exact_value_iff_actual_upper N (by omega)).mpr (fun _ legal => upper_bound lo legal)

theorem optimal_family (N : ℕ) (lo : 18730 ≤ N) : ∃ F : Finset (Finset ℤ),
    Legal (Ground N) F ∧ F.card=B N ∧ ∀ G, Legal (Ground N) G → G.card≤F.card := by
  obtain ⟨F,legal,card⟩ := Construction45.szabo_lower_construction N (by omega)
  exact ⟨F,legal,card,fun G h => (upper_bound lo h).trans card.ge⟩

#print axioms upper_bound
#print axioms exact_value
#print axioms optimal_family
end JSP233.IntersectionWindow
