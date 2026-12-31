module

public import Erdos272.Graded.N400.GradeStrip
public import Erdos272.Graded.N400.GradeQuote
import all Erdos272.Counting.N712.GapCoreMoment

@[expose] public section
namespace JSP233.GradeStrip
open StarCompletion APGeometry APCount41 PreparedClasses50 ResidueRoot47
open DenseDeletion40 RootModel291012 GapCoreMoment
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {N c L R m k h : ℕ} {P T S : Finset ℤ} {F : Finset (Finset ℤ)}

def aps (F : Finset (Finset ℤ)) (c : ℕ) := Avoiders (F.filter IsAP) (c:ℤ)

theorem data (mem : S∈aps F c) : S∈F ∧ IsAP S ∧ (c:ℤ)∉S :=
  let h := Finset.mem_filter.mp mem
  ⟨(Finset.mem_filter.mp h.1).1,(Finset.mem_filter.mp h.1).2,h.2⟩

theorem sides (g : Start N c L R F P T) (mem : S∈aps F c) :
    Low S≤(L:ℤ) ∧ (R:ℤ)≤High S :=
  endpoints g (data mem).1 (data mem).2.1 (data mem).2.2

/-- Before the first crossing, both endpoints are strictly right of the
root. At the first crossing, all rooted members leave the root residue. -/
structure Cross (N c m k : ℕ) (F : Finset (Finset ℤ)) : Prop where
  key : k=0 ∨ 2≤k ∧ k≤m
  shift : ∀ S∈aps F c,Step S≤m → k=0 ∨ Step S<k → (c:ℤ)<Low S
  hit : ∀ S∈RootPart F (c:ℤ),(S∩Outside (Ground N) c k).Nonempty

theorem first (g : Start N c L R F P T) (m : ℕ) : ∃ k, Cross N c m k F := by
  let A := (aps F c).filter fun S => Step S≤m ∧ Low S≤(c:ℤ)
  have all {S : Finset ℤ} (mem : S∈F) (miss : (c:ℤ)∉S) (k : ℕ)
      (off : ∀ x∈S,¬(k:ℤ)∣x-c) :
      ∀ U∈RootPart F (c:ℤ),(U∩Outside (Ground N) c k).Nonempty := by
    intro U hu
    obtain ⟨u,r⟩ := Finset.mem_filter.mp hu
    obtain ⟨x,hx⟩ := isAP_nonempty (g.legal.2 U u S mem (fun eq => miss (eq ▸ r)))
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨a,Finset.mem_filter.mpr ⟨g.legal.1 _ u a,off x b⟩⟩⟩
  rcases A.eq_empty_or_nonempty with e|ne
  · refine ⟨0,.inl rfl,?_,all (Finset.mem_sdiff.mp g.right_member).1 g.right_avoids 0 ?_⟩
    · intro S hs step _
      exact lt_of_not_ge fun le => (Finset.not_nonempty_iff_eq_empty.mpr e)
        ⟨S,Finset.mem_filter.mpr ⟨hs,step,le⟩⟩
    intro x hx
    have := g.right_lower _ hx
    have := g.root_left
    simp only [Nat.cast_zero,zero_dvd_iff]
    omega
  obtain ⟨S,hs,least⟩ := Finset.exists_min_image A Step ne
  obtain ⟨mem,small,left⟩ := Finset.mem_filter.mp hs
  obtain ⟨u,ap,miss⟩ := data mem
  obtain ⟨pos,p,rep⟩ := actual_step ap
  have off (x) (hx : x∈S) : ¬(Step S:ℤ)∣x-c := by
    intro dv
    have low := (low_spec (isAP_nonempty ap)).1
    have rc := g.root_left.trans_le g.left_right
    have right := (sides g mem).2
    apply miss
    refine apAt_fill rep low (high_spec (isAP_nonempty ap)).1 left (by omega) ?_
    have d := dvd_sub (apAt_dvd_sub rep low hx) dv
    rwa [sub_sub_sub_cancel_left] at d
  have many : 2≤Step S := by
    by_contra! h
    have z := off _ (low_spec (isAP_nonempty ap)).1
    simp [show Step S=1 by omega] at z
  refine ⟨Step S,.inr ⟨many,small⟩,?_,all u miss _ off⟩
  intro U hu step early
  by_contra! l
  have := least U (Finset.mem_filter.mpr ⟨hu,step,l⟩)
  omega

/-- Count unit intervals by their left endpoints. The witness P starts at
or after L, so all L-c columns have a nonnegative length bound. -/
theorem unit_triangle (g : Start N c L R F P T) (large : ∀ S∈F,(c:ℤ)∉S → h<S.card) :
    let J := (aps F c).filter fun S => Step S=1
    let x := L-c
    2*J.card+x*x≤2*(N-c-h)*x+x := by
  let J := (aps F c).filter fun S => Step S=1
  let x := L-c
  let b := N-c-h
  have cl := g.root_left
  have lr := g.left_right
  have sub : P⊆Finset.Icc (L:ℤ) (N:ℤ) := fun a ha => Finset.mem_Icc.mpr
    ⟨g.right_lower _ ha, ((mem_ground _ _).mp (g.legal.1 _ (Finset.mem_sdiff.mp g.right_member).1 ha)).2⟩
  have fit := (large _ (Finset.mem_sdiff.mp g.right_member).1 g.right_avoids).trans_le
    (Finset.card_le_card sub)
  rw [Int.card_Icc] at fit
  let col := fun i : ℕ => (Finset.range (b-i)).image fun j : ℕ =>
    Finset.Icc ((c:ℤ)+1+i) ((N:ℤ)-j)
  have cover : J⊆(Finset.range x).biUnion col := by
    intro S hs
    obtain ⟨mem,one⟩ := Finset.mem_filter.mp hs
    obtain ⟨u,ap,out⟩ := data mem
    obtain ⟨hl,hr⟩ := sides g mem
    have last := (mem_ground N _).mp (g.legal.1 _ u (high_spec (isAP_nonempty ap)).1)
    have small := large S u out
    have eq := actual_step_one_Icc ap one
    have size : S.card=((High S+1-Low S).toNat) := congrArg Finset.card eq |>.trans (Int.card_Icc ..)
    have miss : (c:ℤ)∉Finset.Icc (Low S) (High S) := by rwa [←eq]
    rw [Finset.mem_Icc] at miss
    unfold x col b
    refine Finset.mem_biUnion.mpr ⟨(Low S-c-1).toNat,Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨((N:ℤ)-High S).toNat,Finset.mem_range.mpr (by omega),?_⟩⟩
    exact Eq.trans (by congr 1 <;> omega) eq.symm
  have row (i) (hi : i∈Finset.range x) : (col i).card+i≤b := by
    have sz : (col i).card≤b-i := Finset.card_image_le.trans_eq (Finset.card_range _)
    have := Finset.mem_range.mp hi
    unfold x b at *
    omega
  have bound := Finset.sum_le_sum row
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul] at bound
  have count := (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have id : 2*(∑ i∈Finset.range x,i)+x=x*x := by
    clear bound count row cover
    induction x with
    | zero => simp
    | succ x ih => rw [Finset.sum_range_succ]; nlinarith
  change 2*J.card+x*x≤2*b*x+x
  linarith only [bound,count,id]

end
end JSP233.GradeStrip
