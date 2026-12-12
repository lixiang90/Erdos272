module

public import Erdos272.Retention.N19016.RootFromAxes
public import Erdos272.Retention.N18000.LowerStart

@[expose] public section
namespace JSP233.FringeWindow
open StarCompletion PrivatePairExistence IntrinsicTriples208 RootModel291012 DenseDeletion40
open scoped Classical BigOperators
set_option autoImplicit false

/-- A preliminary width of 28 percent already forces every avoider to
contain more than five elevenths of the ground. -/
private theorem avoider {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T S : Finset ℤ}
    (lo : 13906≤N) (hi : N<2^16) (g : Start N c L R F P T)
    (left : (L:ℝ)<N/6) (broad : (L:ℝ)+((N:ℝ)-R)<28*N/100)
    (mem : S∈F) (miss : (c:ℤ)∉S) : 5*N<11*S.card := by
  by_contra! short
  have n : (13906:ℝ)≤N := by exact_mod_cast lo
  have sn : 11*(S.card:ℝ)≤5*N := by exact_mod_cast short
  have obs := RootObstruction20258.actual (by omega : 11000≤N) hi g.root_mem g.legal g.near_card g.root
  have ap := RootAvoidingSteps20258.actual_progressions (by omega : 11000≤N) hi g
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2≤N) g.legal mem miss (by omega)
  unfold ShortTransversal20258.rootPrice at quad
  have nn := mul_le_mul_of_nonneg_right n (Nat.cast_nonneg (α:=ℝ) N)
  have cl : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
  have rn : (R:ℝ)≤N := by exact_mod_cast g.right_ground
  have c0 := Nat.cast_nonneg (α:=ℝ) c
  have l0 := Nat.cast_nonneg (α:=ℝ) L
  have sq := pow_le_pow_left₀ c0 (cl.trans left.le) 2
  have span := pow_le_pow_left₀ (add_nonneg l0 (sub_nonneg.mpr rn)) broad.le 2
  have cross := mul_nonneg c0 (sub_nonneg.mpr rn)
  have pay := mul_nonneg (sub_nonneg.mpr sn) (show 0≤17*(N:ℝ)-11*S.card-33 by linarith only [sn,n])
  nlinarith only [obs,ap,quad,cross,sq,span,sq_nonneg ((L:ℝ)-((N:ℝ)-R)),pay,n,nn,left,cl,broad]

/-- Feeding the improved size estimate into the triple capacity cuts the
number of omitted members from 8N to at most 13N/4. -/
theorem omitted {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 13906≤N) (hi : N<2^16) (g : Start N c L R F P T)
    (left : (L:ℝ)<N/6) (broad : (L:ℝ)+((N:ℝ)-R)<28*N/100) :
    ((TerminalDeficit51.OmittedAvoiders N 12 F (c:ℤ)).card:ℝ)≤(13/4)*N := by
  let A := TerminalDeficit51.OmittedAvoiders N 12 F (c:ℤ)
  have sub : A⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have law : Legal (Ground N) A := ⟨fun S hs => g.legal.1 S (sub hs),
    fun S hs T ht => g.legal.2 S (sub hs) T (sub ht)⟩
  have cap := actual_capacity law
  rw [ground_card] at cap
  have bound : (∑ S∈A,((Pool S).card:ℝ))≤N.choose 3 := by exact_mod_cast cap
  have amount : (A.card:ℝ)*(25*(N:ℝ)^2/484)≤(N.choose 3:ℝ) := by
    rw [show (A.card:ℝ)*(25*(N:ℝ)^2/484)=∑ _S∈A,25*(N:ℝ)^2/484 by simp]
    apply le_trans _ bound
    apply Finset.sum_le_sum
    intro S hs
    have big := avoider lo hi g left broad (sub hs) (Finset.mem_filter.mp hs).2
    have nr : 5*(N:ℝ)≤11*S.card := by exact_mod_cast big.le
    have sq := pow_le_pow_left₀ (by positivity : 0≤5*(N:ℝ)) nr 2
    apply le_trans _ (RootAvoiderCount20258.pool_quarter (by omega : N≤2^18)
      (g.legal.1 S (sub hs)) (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1 (by omega))
    nlinarith only [sq]
  have pos : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  rw [APResidual208.cast_choose_three] at amount
  have cube := mul_le_mul_of_nonneg_right pos (sq_nonneg (N:ℝ))
  apply le_of_mul_le_mul_right _ (show 0<(N:ℝ)^2 by positivity)
  change (A.card:ℝ)*_≤_
  nlinarith only [amount,cube,pos]

#print axioms omitted
end JSP233.FringeWindow
