module

public import Erdos272.Counting.N18818.SmallCut
public import Erdos272.Global.N20258.CutoffFamily20258

@[expose] public section
namespace JSP233.IntersectionWindow
open StarCompletion PrivatePairExistence
set_option autoImplicit false

/-- Retain the whole first-hit credit of a real crooked omitter when estimating
the short progression layer. The three-point improvement in its rounded slope
alone would lose a useful constant. -/
theorem small42 {N : ℕ} {F : Finset (Finset ℤ)} (lo : 18730 ≤ N)
    (legal : Legal (Ground N) F) (omits : ShortLayer.Omitters N F) : F.card ≤ B N := by
  by_cases old : 18765 ≤ N
  · exact ShortLayer.cover42 old legal omits
  by_cases short : ∃ S ∈ F, S.card ≤ 40
  · obtain ⟨S,mem,sz⟩ := short
    exact FortyFourFamily20258.of_member (by omega) (by omega) legal mem omits (by omega)
  have large (S : Finset ℤ) (h : S ∈ F) : 41 ≤ S.card := by
    by_contra! tiny; exact short ⟨S,h,by omega⟩
  obtain ⟨P,mem,_,size⟩ := omits 1 ((mem_ground _ _).mpr ⟨le_rfl,by omega⟩)
  have cap := CutoffFamily20258.fixed_cap (m:=42) (a:=42) legal (by decide) le_rfl
    (by omega) (by omega) ⟨P,mem,size⟩ omits
  norm_num [CutoffFamily20258.fixedCap,FixedSmallScalars82427.Coefficient,
    FixedSmallScalars82427.Credit,Nat.choose_two_right] at cap
  have credit : ((CrookedMembers F).card : ℝ)+73228 ≤ 1723*(N : ℝ) := by linarith only [cap]
  have total := ShortLayer.count (by omega) (by omega) legal large
  dsimp only at total
  have start : (18730 : ℝ) ≤ N := by exact_mod_cast lo
  have upper : (F.card : ℝ) ≤ (N.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    nlinarith only [total,credit,start,sq_nonneg ((N : ℝ)-18730)]
  have card : F.card ≤ N.choose 2 := by exact_mod_cast upper
  unfold B; omega

end JSP233.IntersectionWindow
