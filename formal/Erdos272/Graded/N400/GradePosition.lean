module

public import Erdos272.Graded.N400.GradeEscape
public import Erdos272.Counting.N704.OutsideTailBound

@[expose] public section
namespace JSP233.GradePosition
open StarCompletion StarResources30 CrossLine30 JointResources31 HarmonicAbel29
open LowSteps32 APGeometry AffineLine30 StaircaseGeometry NonIntervalAP47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

def edge (N : ℕ) (c : ℤ) := min (leftCapacity c) (rightCapacity N c)

private theorem sides {N : ℕ} {c : ℤ} (hc : c∈Ground N) :
    (leftCapacity c:ℤ)=c-1 ∧ (rightCapacity N c:ℤ)=N-c := by
  obtain ⟨a,b⟩ := (mem_ground N c).mp hc
  exact ⟨Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)⟩

/-- Use the actual position of the root in every step class. A class
with maximal extents i,j has at most ij+i+j members. -/
theorem rooted {N : ℕ} {c : ℤ} {F : Finset (Finset ℤ)}
    (lo : 400≤N) (hi : N≤698) (hc : c∈Ground N)
    (inside : ∀ S∈F, S⊆Ground N) (ap : ∀ S∈F, IsAP S)
    (root : Rooted F c) (long : ∀ S∈F, 4≤S.card) :
    (F.card:ℝ)≤1.644*edge N c*((N:ℝ)-edge N c)+6.05*N := by
  let k := (N-1)/3
  let x := leftCapacity c
  let y := rightCapacity N c
  have cap : x+y=N-1 := by
    obtain ⟨a,b⟩ := sides hc
    unfold x y
    omega
  have total : (x:ℝ)+y≤N := by exact_mod_cast (show x+y≤N by omega)
  have prod : (x:ℝ)*y≤edge N c*((N:ℝ)-edge N c) := by
    change (x:ℝ)*y≤(min x y:ℕ)*((N:ℝ)-(min x y:ℕ))
    rcases le_total x y with h|h
    · rw [min_eq_left h]
      exact mul_le_mul_of_nonneg_left (by linarith only [total]) (by positivity)
    rw [min_eq_right h,mul_comm (x:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [total]) (by positivity)
  have lab : NatLabels c F⊆Finset.Icc 1 k := by
    intro d hd
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨a,b⟩ := MinimumTail.label N c F inside ap root long he
    exact Finset.mem_Icc.mpr ⟨by omega,by unfold k; omega⟩
  have each (d) (hd : d∈NatLabels c F) :
      ((StepClass F (trueStep c) (d:ℤ)).card:ℝ)≤
        (x:ℝ)*y*(1/(d:ℝ)^2)+N*(1/(d:ℝ)) := by
    have pos : 0<d := (Finset.mem_Icc.mp (lab hd)).1
    have dp : (0:ℝ)<d := by exact_mod_cast pos
    obtain ⟨C,hC,valid,bounds⟩ := actual_class_coordinates N c F inside ap root long hc d pos
    have card : (StepClass F (trueStep c) (d:ℤ)).card=C.card := by
      rw [←hC,mapFamily_card c (d:ℤ) (by exact_mod_cast pos),family_card]
    have left : (Height C:ℝ)≤x/(d:ℝ) := by
      apply (le_div_iff₀ dp).mpr
      exact_mod_cast (Nat.le_div_iff_mul_le pos).mp
        (show Height C≤x/d from Finset.sup_le fun p hp =>
          (Nat.le_div_iff_mul_le pos).mpr (bounds p hp).1)
    have right : (Width C:ℝ)≤y/(d:ℝ) := by
      apply (le_div_iff₀ dp).mpr
      exact_mod_cast (Nat.le_div_iff_mul_le pos).mp
        (show Width C≤y/d from Finset.sup_le fun p hp =>
          (Nat.le_div_iff_mul_le pos).mpr (bounds p hp).2)
    rw [card]
    have shape : (C.card:ℝ)≤(Height C:ℝ)*(Width C:ℝ)+(Height C:ℝ)+(Width C:ℝ) := by
      exact_mod_cast valid_coordinates_card C valid
    have p := mul_le_mul left right (by positivity) (by positivity)
    rw [div_mul_div_comm,←pow_two] at p
    rw [←mul_div_assoc,←mul_div_assoc,mul_one,mul_one]
    have q := div_le_div_of_nonneg_right total dp.le
    rw [add_div] at q
    linarith only [shape,left,right,p,q]
  have sum := (Finset.sum_le_sum each).trans (Finset.sum_le_sum_of_subset_of_nonneg lab
    (by intro d _ _; positivity))
  rw [sum_nat_class_card c F ap root,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at sum
  have inv : (∑ d∈Finset.Icc 1 k,(1:ℝ)/(d:ℝ)^2)≤1.644 := by
    rw [show Finset.Icc 1 k=insert 1 (Finset.Icc 2 k) from by
      ext d; simp only [Finset.mem_insert,Finset.mem_Icc]; unfold k; omega,
      Finset.sum_insert (by simp)]
    norm_num only [Nat.cast_one,one_pow,div_one]
    linarith only [OutsideTailBound.reciprocal (N:=k) (by unfold k; omega) (by unfold k; omega)]
  have harm := Dual1310Harmonic.bound 236 6050 (show k≤236 by unfold k; omega) (by decide +kernel)
  change (F.card:ℝ)≤_+N*Harmonic k at sum
  linarith only [sum,prod,mul_le_mul_of_nonneg_left inv (show 0≤(x:ℝ)*y by positivity),
    mul_le_mul_of_nonneg_left harm (Nat.cast_nonneg (α:=ℝ) N)]

/-- Longer than half the ground forces a unit interval on the longer
side. With j sites left over it has only j+1 possible positions. -/
theorem triangle {N W : ℕ} {c : ℤ} {F : Finset (Finset ℤ)}
    (lo : 400≤N) (hc : c∈Ground N) (sw : W≤498)
    (inside : ∀ S∈F, S⊆Ground N) (ap : ∀ S∈F, IsAP S)
    (out : ∀ S∈F, c∉S) (long : ∀ S∈F, 1000*N≤1000*S.card+W*N) :
    let k := W*N/1000-edge N c
    2*F.card≤k*(k+1) := by
  let k := W*N/1000-edge N c
  let C (j : ℕ) := (Finset.range (j+1)).image fun i : ℕ =>
    if 2*c≤N+1 then Finset.Icc (c+i+1) ((N:ℤ)-j+i) else Finset.Icc (1+(i:ℤ)) (c-1-j+i)
  have cover : F⊆(Finset.range k).biUnion C := by
    intro S hs
    have length := long S hs
    have size : (N:ℤ)+1<2*(S.card:ℤ) := by
      have := Nat.mul_le_mul_right N sw
      omega
    have ground := inside S hs
    rw [StarBoundConcrete30.ground_eq_Icc] at ground
    obtain ⟨d,p,hd,hp⟩ := (isAP_iff_exists_APAt S).mp (ap S hs)
    have span := apAt_card_span hd ⟨p,hp⟩ ground
    have eq : d=1 := by
      by_contra ne
      have := hd.1
      have := mul_le_mul_of_nonneg_right (by omega : (2:ℤ)≤d) (by omega : 0≤(S.card:ℤ)-1)
      omega
    subst d
    obtain ⟨a,b,he⟩ := actual_step_one_interval hd
    have miss := out S hs
    rw [he] at ground miss length size ⊢
    rw [Int.card_Icc] at length size
    rw [Finset.mem_Icc] at miss
    have l := (Finset.mem_Icc.mp (ground (Finset.mem_Icc.mpr (by omega : a≤a ∧ a≤b)))).1
    have r := (Finset.mem_Icc.mp (ground (Finset.mem_Icc.mpr (by omega : a≤b ∧ b≤b)))).2
    obtain ⟨x,y⟩ := sides hc
    unfold k edge
    by_cases side : 2*c≤N+1
    · refine Finset.mem_biUnion.mpr ⟨((N:ℤ)-c-(b+1-a)).toNat,Finset.mem_range.mpr (by omega),
        Finset.mem_image.mpr ⟨(a-c-1).toNat,Finset.mem_range.mpr (by omega),?_⟩⟩
      rw [ite_eq_left side]
      congr 1 <;> omega
    refine Finset.mem_biUnion.mpr ⟨(c-1-(b+1-a)).toNat,Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨(a-1).toNat,Finset.mem_range.mpr (by omega),?_⟩⟩
    rw [ite_eq_right side]
    congr 1 <;> omega
  have bound := ((Finset.card_le_card cover).trans Finset.card_biUnion_le).trans
    (Finset.sum_le_sum (fun j _ => show (C j).card≤j+1 from
      Finset.card_image_le.trans_eq (Finset.card_range _)))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one] at bound
  have id : 2*(∑ i∈Finset.range k,i)+k=k*k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ]; nlinarith
  dsimp only
  change 2*F.card≤k*(k+1)
  nlinarith only [bound,id]

end JSP233.GradePosition
