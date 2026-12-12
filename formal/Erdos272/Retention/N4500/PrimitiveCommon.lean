module

public import Erdos272.Retention.N4500.PrimitiveStart
public import Erdos272.Retention.N4500.PrimitiveProfile
public import Erdos272.Retention.N4500.PrimitiveAxes
public import Erdos272.Retention.N4500.PrimitiveSupply
public import Erdos272.Global.N19016.CompressedResult

@[expose] public section
namespace JSP233.PrimitiveWindow
open StarCompletion DenseDeletion40 RootModel291012
set_option autoImplicit false

/-- High density pays for the omitted sets. Two projected inequalities then
supply the row matching and the last recovery step. -/
private theorem restore {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 4500≤N) (hi : N<5000) (g : Start N c L R F P T) : F.card≤B N := by
  classical
  obtain ⟨amount,strong,span,unit,density⟩ := PrimitiveAxes.actual lo hi g
  have iv := RootIntervals20258.actual_intervals g unit
  have omitted : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have lpos : 1≤L := by have := g.root_left; omega
  have bad : ∀ S∈Omitted N c F, ¬IsAP S :=
    fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have dense (S) (hs : S∈Omitted N c F) : ((N:ℝ)+Width N L R)/2 < S.card := by
    have h := density S (omitted hs) (Finset.mem_filter.mp hs).2
    have bound : 69*(N:ℝ)<100*S.card := by exact_mod_cast h
    linarith only [bound,span]
  have core := RootIntervals20258.actual_core g iv
  have paid := HalfTrace94488.actual_high_density_card lpos g.left_right g.right_ground
    g.legal omitted bad core dense
  obtain ⟨u,key⟩ := PrimitiveReturn.keys lpos g.left_right g.right_ground g.legal omitted bad core dense
  have width : Width N L R=((L+(N-R):ℕ):ℝ) := by simp only [Width,Nat.cast_add,Nat.cast_sub g.right_ground]
  have e : ((Omitted N c F).card:ℝ)+1≤Width N L R := by linarith only [paid]
  have cl := g.root_left
  have nlo : (4500:ℝ)≤N := by exact_mod_cast lo
  have sharp := PrimitiveAxes.sharpen nlo (Nat.cast_nonneg _) (by rw [width]; positivity) strong 0 (127/625) (343/1000)
    (by linarith only [e]) (by norm_num [PrimitiveAxes.Check,PrimitiveAxes.Test])
    (by norm_num) (by norm_num [PrimitiveAxes.Test])
  have left : 625*L≤127*N := by exact_mod_cast (show 625*(L:ℝ)≤127*N by linarith only [sharp.1])
  rw [width] at sharp
  have short : 1000*(L+(N-R))≤343*N := by
    exact_mod_cast (show 1000*((L+(N-R):ℕ):ℝ)≤343*N by linarith only [sharp.2])
  obtain ⟨gap,reach,corner⟩ := PrimitiveSupply.of_profile (b:=N-R) lo cl.le (by
    rw [Nat.cast_sub g.right_ground]
    unfold PrimitiveProfile.Gates at amount
    linarith only [amount,e])
  exact PrimitiveRestore.restore g (by omega) (by omega) ⟨left,short,gap,hi,reach,corner⟩ key iv

theorem common_upper {N : ℕ} {F : Finset (Finset ℤ)} (lo : 4500≤N) (hi : N<5000)
    (legal : Legal (Ground N) F) (root : ∃ c∈Ground N, ∀ S∈Retained N 12 F, ¬IsAP S → c∈S) :
    F.card≤B N := by
  by_cases near : B N≤F.card
  · rcases PrimitiveStart.actual_initial_preparation (by omega) (by omega) legal near root with paid|start
    · exact paid
    obtain ⟨H,c,L,R,P,T,_,card,g⟩ := start
    exact card ▸ restore lo hi g
  · omega

#print axioms common_upper
end JSP233.PrimitiveWindow
