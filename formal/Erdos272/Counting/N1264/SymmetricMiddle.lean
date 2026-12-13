module

public import Erdos272.Counting.N1264.SymmetricRectangle
public import Erdos272.Arithmetic.N1264.SymmetricMoment
public import Erdos272.Arithmetic.N2300.ClippedError

@[expose] public section
namespace JSP233.SymmetricMiddle
open CoprimeDensity52 MiddleJoint51 ResourceSymmetry56 LocalizedMiddle208
open GcdResource208 CovarianceScalar213 SymmetricSieve
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- The sum of the unshifted triangles, unlike a density estimate at
each spacing, uses each unordered pair of integers exactly once. -/
theorem central {N c L R : ℕ} (small : c≤790) (cl : c≤L) (lr : L≤R) (rn : R≤N) (hi : N≤1310)
    (phase : (L:ℝ)-c≤Alpha*c)
    (e : ℕ→ℕ) (he : ∀d∈Finset.Icc 1 N,(L-c)/d≤e d ∧ e d≤(R-c)/d) :
    ((∑d∈Finset.Icc 1 N,ResourceCount (c/d) ((L-c)/d) ((R-c)/d) (e d) : ℕ) : ℝ)+
      (3/25)*L*((L:ℝ)-c)≤(R:ℝ)^2/2-K*L^2+(9/5)*c := by
  let base (d : ℕ) := ((coprimeRectangle (c/d) ((R-c)/d)).card:ℝ) +
    (UpperTriangle 0 ((R-c)/d)).card
  let fee (d : ℕ) := (4316/10000)*((c/d:ℕ):ℝ)^2+(27/100)*((c/d:ℕ):ℝ)-
    (UpperTriangle 0 (c/d)).card
  let gap (d : ℕ) := ((c/d:ℕ):ℝ)*((L-c)/d:ℕ)
  have price (d) (hd : d∈Finset.Icc 1 N) :
      (ResourceCount (c/d) ((L-c)/d) ((R-c)/d) (e d):ℝ)≤base d+fee d-gap d := by
    obtain ⟨low,high⟩ := he d hd
    have cut := resource_frontier_identity (C:=c/d) low high
    rw [←actual_triangle_totient,←actual_triangle_totient] at cut
    have r := row ((Nat.div_le_self c d).trans small)
      (high.trans ((Nat.div_le_self ..).trans ((Nat.sub_le R c).trans (rn.trans hi))))
    dsimp only [base,fee,gap]
    linarith only [cut,r]
  have sum := Finset.sum_le_sum price
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib] at sum
  have raw : (∑ d∈Finset.Icc 1 N,base d) =
      (R:ℝ)^2/2-(c:ℝ)^2/2-((R:ℝ)-c)/2 := by
    simpa only [base,Nat.cast_sum,Nat.cast_add] using physical_base_identity (cl.trans lr) rn
  have paid : (∑ d∈Finset.Icc 1 N,fee d) ≤ (1/2-K)*(c:ℝ)^2+(9/5)*c :=
    moment small (cl.trans (lr.trans rn))
  have charge : (c:ℝ)*((L:ℝ)-c)≤∑ d∈Finset.Icc 1 N,gap d := by
    by_cases n : 1≤N
    · have h := Finset.single_le_sum (s:=Finset.Icc 1 N) (f:=gap)
        (fun _ _ => by unfold gap; positivity) (Finset.mem_Icc.mpr ⟨le_rfl,n⟩)
      simpa only [gap,Nat.div_one,Nat.cast_sub cl] using h
    · simp [show c=0 by omega,gap]
  have cp := Nat.cast_nonneg (α:=ℝ) c
  have main := ClippedError.central cp (sub_nonneg.mpr (show (c:ℝ)≤L by exact_mod_cast cl)) phase
  rw [show (c:ℝ)+((L:ℝ)-c)=L by ring] at main
  rw [Nat.cast_sum]
  linarith only [sum,raw,paid,charge,main,show (c:ℝ)≤R by exact_mod_cast cl.trans lr]

/-- Take the tangent of the logarithm at the square root of L/128.
Squaring now gives an affine upper bound for the full log polynomial. -/
private theorem tangent {L : ℝ} (h : 1≤L) :
    FrontierSum208.Polynomial (Real.log L) ≤ 177/10+416/10000*L := by
  have hp : 0<L := by linarith only [h]
  let u := Real.sqrt (L/128)
  have pos : 0<u := Real.sqrt_pos.2 (by positivity)
  have sq : u^2=L/128 := Real.sq_sqrt (by positivity)
  have eq : Real.log (L/128)=2*Real.log u := by
    rw [←sq,Real.log_pow]
    norm_num
  rw [Real.log_div hp.ne' (by norm_num),show (128:ℝ)=2^7 by norm_num,Real.log_pow] at eq
  norm_num at eq
  have two : Real.log 2≤347/500 := Real.log_two_lt_d9.le.trans (by norm_num)
  have le : Real.log L ≤ 1429/500+2*u := by
    linarith only [eq,two,Real.log_le_sub_one_of_pos pos]
  have power := pow_le_pow_left₀ (Real.log_nonneg h) le 2
  unfold FrontierSum208.Polynomial
  linarith only [power,le,sq,sq_nonneg (u-1),hp]

private theorem outer {L c : ℕ} (one : 1≤L) (cl : c≤L) :
    -(L:ℝ)^2/2+L*FrontierSum208.Polynomial (Real.log L)+(3/25)*L*((L:ℝ)-c)≤
      -K*(L:ℝ)^2+7*L-(26/5)*c+620 := by
  have pos := Nat.cast_nonneg (α:=ℝ) L
  have price := mul_le_mul_of_nonneg_left (tangent (show (1:ℝ)≤L by exact_mod_cast one)) pos
  unfold K
  by_cases high : 26/5≤(3/25)*(L:ℝ)
  · linarith only [price,mul_le_mul_of_nonneg_right high (Nat.cast_nonneg (α:=ℝ) c),
      sq_nonneg ((L:ℝ)-577/5),sq_nonneg (L:ℝ),pos]
  · have h := mul_nonneg (sub_nonneg.mpr (show (c:ℝ)≤L by exact_mod_cast cl))
      (sub_nonneg.mpr (not_le.mp high).le)
    linarith only [price,h,sq_nonneg ((L:ℝ)-48),sq_nonneg (L:ℝ),pos]

def fee (L c : ℕ) : ℝ := if (L:ℝ)-c≤Alpha*c then 0 else 620

theorem resource {N c L R : ℕ} (one : 1≤L) (small : c≤790) (cl : c≤L) (lr : L≤R)
    (rn : R≤N) (hi : N≤1310) (e : ℕ→ℕ)
    (he : ∀d∈Finset.Icc 1 N,(L-c)/d≤e d ∧ e d≤(R-c)/d) :
    ((∑d∈Finset.Icc 1 N,ResourceCount (c/d) ((L-c)/d) ((R-c)/d) (e d) : ℕ) : ℝ)+
      (3/25)*L*((L:ℝ)-c)≤(R:ℝ)^2/2-K*L^2+7*L-(26/5)*c+fee L c := by
  unfold fee
  split
  · next phase =>
    linarith only [central small cl lr rn hi phase e he,show (c:ℝ)≤L by exact_mod_cast cl]
  next phase =>
    obtain ⟨hF,_,hU⟩ := CovarianceWindow213.finite_frontiers (by omega : N≤720896)
    have old := CovarianceResource213.actual_old_strong_main one cl lr rn (by omega) e he hF hU
    have eq := CovarianceResource213.low_main_identity (le_of_not_ge phase)
    rw [show (c:ℝ)+((L:ℝ)-c)=L by ring] at eq
    linarith only [old,eq,outer one cl]

#print axioms resource
end
end JSP233.SymmetricMiddle
