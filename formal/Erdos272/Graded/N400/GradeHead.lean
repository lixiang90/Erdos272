module

import all Erdos272.Retention.N1000.VisibleExterior
public import Erdos272.Retention.N1000.VisibleExterior
public import Erdos272.Retention.N850.ChainHead
public import Erdos272.Counting.N3400.CoverParity

@[expose] public section
namespace JSP233.GradeHead
open StarCompletion APGeometry APCount41
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

private def value (n : ℕ) : ℕ :=
  (n/2+1)*76839840+(n/3+1)*51226560+(n/4+1)*38419920+(n/5+1)*30735936+(n/6+1)*25613280+(n/7+1)*21954240+(n/8+1)*19209960+(n/9+1)*17075520+(n/10+1)*15367968+(n/11+1)*13970880

/-- One one-dimensional residue estimate serves both endpoints. -/
private theorem rounding {n : ℕ} (lo : 1≤n) (hi : n≤698) :
    ∑ d∈Finset.Icc 2 11, ((n/d+1:ℕ):ℝ)/d ≤ (85758209/153679680:ℝ)*n+193/100 := by
  have ok : (List.range' 1 698).all (fun k => decide (value k≤85758209*k+296601782))=true :=
    by decide +kernel
  have check := of_decide_eq_true (List.all_eq_true.mp ok n (List.mem_range'_1.mpr ⟨lo,by omega⟩))
  have bound : (value n:ℝ)≤85758209*n+296601782 := by exact_mod_cast check
  rw [show Finset.Icc 2 11 = ({2,3,4,5,6,7,8,9,10,11} : Finset ℕ) by decide]
  norm_num [value] at bound ⊢
  linarith only [bound]

private theorem product (a b d : ℕ) (pos : 0<d) :
    (((a/d+1)*(b/d+1):ℕ):ℝ) ≤ (b:ℝ)*(((a/d+1:ℕ):ℝ)/d)+
      (a:ℝ)*(((b/d+1:ℕ):ℝ)/d)-(a:ℝ)*b*(1/(d:ℝ)^2)+1 := by
  have dp : (0:ℝ)<d := by exact_mod_cast pos
  have left (x : ℕ) : ((x/d:ℕ):ℝ)≤(x:ℝ)/d := by
    apply (le_div_iff₀ dp).mpr
    exact_mod_cast Nat.div_mul_le_self x d
  have right : (a:ℝ)/d≤((a/d:ℕ):ℝ)+1 := by
    apply (div_le_iff₀ dp).mpr
    exact_mod_cast ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (a/d))).le
  have fee := mul_le_mul_of_nonneg_left (left b) (sub_nonneg.mpr right)
  push_cast
  have eq : (a:ℝ)*b*(1/(d:ℝ)^2)=(a/d:ℝ)*(b/d:ℝ) := by ring
  rw [eq]
  have low := left a
  simp only [div_eq_mul_inv] at fee low ⊢
  linarith only [fee,low]

theorem bound {N L R : ℕ} {U : Finset (Finset ℤ)} (lo : 2≤L) (lr : L≤R)
    (rn : R<N) (hi : N<699) (legal : Legal (Ground N) U)
    (ap : ∀ S∈U, IsAP S) (steps : ∀ S∈U, Step S∈Finset.Icc 2 11)
    (ends : ∀ S∈U, Low S≤(L:ℤ) ∧ (R:ℤ)≤High S) :
    (U.card:ℝ)≤85758209/153679680*L*((N:ℝ)-R)+193/100*L+1373/1000*((N:ℝ)-R)+10 := by
  let a := L-1
  let b := N-R
  have maps : Set.MapsTo Step (↑U : Set (Finset ℤ)) (Finset.Icc 2 11) := steps
  have part : (U.card:ℝ)=∑ d∈Finset.Icc 2 11, ((U.filter (fun S => Step S=d)).card:ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise maps
  have each (d : ℕ) : (U.filter (fun S => Step S=d)).card≤(a/d+1)*(b/d+1) := by
    let V := U.filter (fun S => Step S=d)
    have sub : V⊆U := Finset.filter_subset _ _
    apply CoverParity.rectangle (N:=N) (L:=L) (k:=1) (R:=R) (F:=V)
      ⟨fun S hs => legal.1 S (sub hs),fun S hs T ht => legal.2 S (sub hs) T (sub ht)⟩
      (fun S hs => isAP_nonempty (ap S (sub hs)))
    · intro S hs
      obtain ⟨_,p,hp⟩ := actual_step (ap S (sub hs))
      exact ⟨p,by simpa only [(Finset.mem_filter.mp hs).2] using hp⟩
    · intro S hs
      exact (mem_ground N _).mp (legal.1 S (sub hs) (low_spec (isAP_nonempty (ap S (sub hs)))).1) |>.1
    · exact fun S hs => ends S (sub hs)
  have sum := Finset.sum_le_sum (s:=Finset.Icc 2 11) fun d hd =>
    (Nat.cast_le (α:=ℝ) |>.mpr (each d)).trans (product a b d (by have := Finset.mem_Icc.mp hd; omega))
  have coeff : (∑ d∈Finset.Icc (2:ℕ) 11, 1/(d:ℝ)^2)=85758209/153679680 := by
    rw [show Finset.Icc 2 11 = ({2,3,4,5,6,7,8,9,10,11} : Finset ℕ) by decide]
    norm_num
  simp only [←part,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,coeff,
    Finset.sum_const,nsmul_eq_mul,mul_one,show (Finset.Icc 2 11 : Finset ℕ).card=10 by decide] at sum
  have x := mul_le_mul_of_nonneg_left (rounding (n:=a) (by omega) (by omega)) (Nat.cast_nonneg (α:=ℝ) b)
  have y := mul_le_mul_of_nonneg_left (rounding (n:=b) (by omega) (by omega)) (Nat.cast_nonneg (α:=ℝ) a)
  rw [←Nat.cast_sub rn.le,show (L:ℝ)=a+1 by exact_mod_cast (show L=a+1 by omega)]
  norm_num only [Nat.cast_ofNat] at sum
  change (U.card:ℝ)≤85758209/153679680*((a:ℝ)+1)*b+193/100*(a+1)+1373/1000*b+10
  linarith only [sum,x,y,Nat.cast_nonneg (α:=ℝ) b]

end
end JSP233.GradeHead
