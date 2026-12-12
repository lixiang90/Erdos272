module

public import Erdos272.Retention.N6500.RowStart
public import Erdos272.Retention.N6500.RowProfile
public import Erdos272.Retention.N6500.RowAxes
public import Erdos272.Retention.N6500.RowRestore
public import Erdos272.Retention.N6500.RowSupply
public import Erdos272.Global.N19016.CompressedResult

@[expose] public section
namespace JSP233.RowWindow
open StarCompletion DenseDeletion40 RootModel291012
set_option autoImplicit false

/-- High density pays for the omitted sets. Two projected inequalities then
supply the row matching and the last recovery step. -/
private theorem restore {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 6500≤N) (hi : N<7000) (g : Start N c L R F P T) : F.card≤B N := by
  classical
  obtain ⟨amount,strong,span,unit,density⟩ := RowAxes.actual lo hi g
  have iv := RootIntervals20258.actual_intervals g unit
  have omitted : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have paid := HalfTrace94488.actual_high_density_card
    (by have h := g.root_left; omega : 1≤L) g.left_right g.right_ground g.legal omitted
    (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1)
    (RootIntervals20258.actual_core g iv) (by
      intro S hs
      have h := density S (omitted hs) (Finset.mem_filter.mp hs).2
      have bound : 65*(N:ℝ)<100*S.card := by exact_mod_cast h
      linarith only [bound,span])
  have width : Width N L R=((L+(N-R):ℕ):ℝ) := by simp only [Width,Nat.cast_add,Nat.cast_sub g.right_ground]
  have e : ((Omitted N c F).card:ℝ)+1≤Width N L R := by linarith only [paid]
  have count : (Omitted N c F).card+1≤L+(N-R) := by
    rw [width] at e
    exact_mod_cast e
  have cl := g.root_left
  have nlo : (6500:ℝ)≤N := by exact_mod_cast lo
  have sharp := RowAxes.sharpen nlo (Nat.cast_nonneg _) (by rw [width]; positivity) strong 0 (7/40) (3/10)
    (by linarith only [e]) (by norm_num [RowAxes.Check,RowAxes.Test])
    (by norm_num) (by norm_num [RowAxes.Test])
  have left : 40*L≤7*N := by exact_mod_cast (show 40*(L:ℝ)≤7*N by linarith only [sharp.1])
  rw [width] at sharp
  have short : 10*(L+(N-R))≤3*N := by
    exact_mod_cast (show 10*((L+(N-R):ℕ):ℝ)≤3*N by linarith only [sharp.2])
  obtain ⟨gap,cap⟩ := RowSupply.of_profile (b:=N-R) lo cl.le (by
    rw [Nat.cast_sub g.right_ground]
    unfold RowProfile.Gates at amount
    linarith only [amount,e])
  exact RowRestore.restore g (by omega) (by omega) ⟨left,short,gap⟩ count cap iv

theorem common_upper {N : ℕ} {F : Finset (Finset ℤ)} (lo : 6500≤N) (hi : N<7000)
    (legal : Legal (Ground N) F) (root : ∃ c∈Ground N, ∀ S∈Retained N 12 F, ¬IsAP S → c∈S) :
    F.card≤B N := by
  by_cases near : B N≤F.card
  · rcases RowStart.actual_initial_preparation (by omega) (by omega) legal near root with paid|start
    · exact paid
    obtain ⟨H,c,L,R,P,T,_,card,g⟩ := start
    exact card ▸ restore lo hi g
  · omega

#print axioms common_upper
end JSP233.RowWindow
