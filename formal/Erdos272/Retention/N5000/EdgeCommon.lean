module

public import Erdos272.Retention.N5000.EdgeStart
public import Erdos272.Retention.N5000.EdgeProfile
public import Erdos272.Retention.N5000.EdgeAxes
public import Erdos272.Retention.N5000.EdgeSupply
public import Erdos272.Global.N19016.CompressedResult

@[expose] public section
namespace JSP233.EdgeWindow
open StarCompletion DenseDeletion40 RootModel291012
set_option autoImplicit false

/-- High density pays for the omitted sets. Two projected inequalities then
supply the row matching and the last recovery step. -/
private theorem restore {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 5000≤N) (hi : N<5600) (g : Start N c L R F P T) : F.card≤B N := by
  classical
  obtain ⟨amount,strong,span,unit,density⟩ := EdgeAxes.actual lo hi g
  have iv := RootIntervals20258.actual_intervals g unit
  have omitted : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have paid := HalfTrace94488.actual_high_density_card
    (by have h := g.root_left; omega : 1≤L) g.left_right g.right_ground g.legal omitted
    (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1)
    (RootIntervals20258.actual_core g iv) (by
      intro S hs
      have h := density S (omitted hs) (Finset.mem_filter.mp hs).2
      have bound : 68*(N:ℝ)<100*S.card := by exact_mod_cast h
      linarith only [bound,span])
  have width : Width N L R=((L+(N-R):ℕ):ℝ) := by simp only [Width,Nat.cast_add,Nat.cast_sub g.right_ground]
  have e : ((Omitted N c F).card:ℝ)+1≤Width N L R := by linarith only [paid]
  have count : (Omitted N c F).card+1≤L+(N-R) := by
    rw [width] at e
    exact_mod_cast e
  have cl := g.root_left
  have nlo : (5000:ℝ)≤N := by exact_mod_cast lo
  have sharp := EdgeAxes.sharpen nlo (Nat.cast_nonneg _) (by rw [width]; positivity) strong 0 (49/250) (33/100)
    (by linarith only [e]) (by norm_num [EdgeAxes.Check,EdgeAxes.Test])
    (by norm_num) (by norm_num [EdgeAxes.Test])
  have left : 250*L≤49*N := by exact_mod_cast (show 250*(L:ℝ)≤49*N by linarith only [sharp.1])
  rw [width] at sharp
  have short : 100*(L+(N-R))≤33*N := by
    exact_mod_cast (show 100*((L+(N-R):ℕ):ℝ)≤33*N by linarith only [sharp.2])
  obtain ⟨gap,cap⟩ := EdgeSupply.of_profile (b:=N-R) lo cl.le (by
    rw [Nat.cast_sub g.right_ground]
    unfold EdgeProfile.Gates at amount
    linarith only [amount,e])
  exact EdgeRestore.restore g (by omega) (by omega) ⟨left,short,gap,hi⟩ count cap iv

theorem common_upper {N : ℕ} {F : Finset (Finset ℤ)} (lo : 5000≤N) (hi : N<5600)
    (legal : Legal (Ground N) F) (root : ∃ c∈Ground N, ∀ S∈Retained N 12 F, ¬IsAP S → c∈S) :
    F.card≤B N := by
  by_cases near : B N≤F.card
  · rcases EdgeStart.actual_initial_preparation (by omega) (by omega) legal near root with paid|start
    · exact paid
    obtain ⟨H,c,L,R,P,T,_,card,g⟩ := start
    exact card ▸ restore lo hi g
  · omega

#print axioms common_upper
end JSP233.EdgeWindow
