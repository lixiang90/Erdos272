module

public import Erdos272.Retention.N11000.SourceStart
public import Erdos272.Retention.N10000.SpacingAxes
public import Erdos272.Retention.N10000.SpacingSupply
public import Erdos272.Global.N19016.CompressedResult

@[expose] public section
namespace JSP233.SpacingWindow
open StarCompletion DenseDeletion40 RootModel291012
set_option autoImplicit false

/-- Width one quarter together with density above five eighths
makes the half-trace count strict. -/
private theorem restore {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 10000≤N) (hi : N<11000) (g : Start N c L R F P T) : F.card≤B N := by
  classical
  obtain ⟨small,leftL,span,unit,density⟩ := SpacingAxes.actual lo hi g
  have iv := RootIntervals20258.actual_intervals g unit
  have omitted : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have paid := HalfTrace94488.actual_high_density_card
    (by have h := g.root_left; omega : 1≤L) g.left_right g.right_ground g.legal omitted
    (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1)
    (RootIntervals20258.actual_core g iv) (by
      intro S hs
      have h := density S (omitted hs) (Finset.mem_filter.mp hs).2
      have bound : 5*(N:ℝ)<8*S.card := by exact_mod_cast h
      linarith only [bound,span])
  have width : Width N L R=((L+(N-R):ℕ):ℝ) := by simp only [Width,Nat.cast_add,Nat.cast_sub g.right_ground]
  have e : ((Omitted N c F).card:ℝ)+1≤Width N L R := by linarith only [paid]
  have count : (Omitted N c F).card+1≤L+(N-R) := by
    rw [width] at e
    exact_mod_cast e
  have cl := g.root_left
  have coef : DyadicWidth20258.coefficient L ≤ 207/5 :=
    (DenseAxes.coefficient_at (by omega : 1≤L) small).trans (by norm_num)
  have left : 20*L≤3*N := by exact_mod_cast (show 20*(L:ℝ)≤3*N by linarith only [leftL])
  rw [width] at span
  have short : 4*(L+(N-R))≤N := by
    exact_mod_cast (show 4*((L+(N-R):ℕ):ℝ)≤N by linarith only [span])
  have gates : SourceSupply.Bounds N c L (N-R) := by
    apply SpacingSupply.of_profile lo cl.le left short
    have raw := SpacingProfile.profile (u:=c) (by omega) (by omega) g cl.le (.inr ⟨rfl,unit⟩) _ coef
    rw [Nat.cast_sub g.right_ground]
    dsimp only [Width,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa] at raw e ⊢
    linarith only [raw,e,Nat.cast_nonneg (α:=ℝ) c,show (c:ℝ)≤L by exact_mod_cast cl.le]
  exact DirectRestore20258.actual_restore_with_supply g (by omega) (by omega)
    (SourceSupply.supply (by omega) g.root_left g.left_right g.right_ground gates) count (by omega) iv

theorem common_upper {N : ℕ} {F : Finset (Finset ℤ)} (lo : 10000≤N) (hi : N<11000)
    (legal : Legal (Ground N) F) (root : ∃ c∈Ground N, ∀ S∈Retained N 12 F, ¬IsAP S → c∈S) :
    F.card≤B N := by
  by_cases near : B N≤F.card
  · rcases SourceStart.actual_initial_preparation (by omega) (by omega) legal near root with paid|start
    · exact paid
    obtain ⟨H,c,L,R,P,T,_,card,g⟩ := start
    exact card ▸ restore lo hi g
  · omega

#print axioms common_upper
end JSP233.SpacingWindow
