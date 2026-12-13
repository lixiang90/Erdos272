module

public import Erdos272.Counting.N1200.DescentTriangle
public import Erdos272.Arithmetic.N1120.JointMoment
public import Erdos272.Arithmetic.N2300.ClippedError

@[expose] public section
namespace JSP233.JointTriangle
open DescentTriangle (gain)
open CoprimeDensity52 MiddleJoint51 ResourceSymmetry56 LocalizedMiddle208
open GcdResource208 CovarianceScalar213 SymmetricSieve
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem lower (n d : ℕ) (p : 0<d) :
    ((n:ℝ)/d)^2-2*((n:ℝ)/d)≤((n/d:ℕ):ℝ)^2 := by
  have h : (n:ℝ)/d ≤ ((n/d:ℕ):ℝ)+1 := by
    apply (div_le_iff₀ (by positivity : 0<(d:ℝ))).mpr
    exact_mod_cast ((Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self (n/d))).le
  linarith only [mul_le_mul_of_nonneg_left h (show 0≤(n:ℝ)/d by positivity),
    sq_nonneg (((n/d:ℕ):ℝ)-(n:ℝ)/d)]

private theorem half (n : ℕ) : (n:ℝ)≤2*((n/2:ℕ):ℝ)+1 := by
  exact_mod_cast (show n≤2*(n/2)+1 by omega)

/-- The third spacing pays for the c(L-c)/12 cost in the boundary estimate. -/
private theorem cross (c a : ℕ) :
    (5*(c:ℝ)*a-c-a)/4 + ((c:ℝ)*a-2*c-2*a)/9 ≤
      ∑ d∈Finset.Icc 1 12,((c/d:ℕ):ℝ)*((a/d:ℕ):ℝ) := by
  have inc : ({3,1,2} : Finset ℕ)⊆Finset.Icc 1 12 := by decide
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg inc (by intros; positivity))
  rw [Finset.sum_insert (by decide : (3:ℕ)∉({1,2}:Finset ℕ)),
      Finset.sum_pair (by decide : (1:ℕ)≠2),Nat.div_one,Nat.div_one]
  have p := mul_le_mul_of_nonneg_right (half c) (Nat.cast_nonneg (α:=ℝ) a)
  have q := mul_le_mul_of_nonneg_left (half a) (Nat.cast_nonneg (α:=ℝ) (c/2))
  have h : 2*((c/2:ℕ):ℝ)≤c := by exact_mod_cast (show 2*(c/2)≤c by omega)
  have third (t : ℕ) : (t:ℝ)≤3*((t/3:ℕ):ℝ)+2 := by exact_mod_cast (show t≤3*(t/3)+2 by omega)
  have r := mul_le_mul_of_nonneg_right (third c) (Nat.cast_nonneg (α:=ℝ) a)
  have s := mul_le_mul_of_nonneg_left (third a) (Nat.cast_nonneg (α:=ℝ) (c/3))
  have t : 3*((c/3:ℕ):ℝ)≤c := by exact_mod_cast (show 3*(c/3)≤c by omega)
  linarith only [p,q,h,r,s,t]

/-- Keep just the first twelve terms of the quadratic gain. Their
reciprocal squares already sum to more than 1.56. -/
private theorem first (c a : ℕ) :
    (8175/10000)*(c:ℝ)*a+(447/1000)*(a:ℝ)^2-20*c/100-315*a/100-24 ≤
      ∑ d∈Finset.Icc 1 12,gain (c/d) (a/d) := by
  let D := Finset.Icc 2 12
  have ex : D={2,3,4,5,6,7,8,9,10,11,12} := by decide
  have h : (∑ d∈D,(1:ℝ)/d) ≤ 211/100 := by rw [ex]; norm_num
  have r : (56:ℝ)/100≤∑ d∈D,((1:ℝ)/d)^2 := by rw [ex]; norm_num
  have each (d) (hd : d∈D) :
      (a:ℝ)^2*(1/(d:ℝ))^2-2*a*(1/(d:ℝ))≤((a/d:ℕ):ℝ)^2 := by
    have p : 0<d := by have := (Finset.mem_Icc.mp hd).1; omega
    rw [div_pow,one_pow,←mul_div_assoc,mul_one,←mul_div_assoc,mul_one]
    simpa only [div_pow,←mul_div_assoc] using lower a d p
  have sq := Finset.sum_le_sum each
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum] at sq
  have upper : (∑ d∈D,((a/d:ℕ):ℝ))≤(a:ℝ)*∑ d∈D,(1:ℝ)/d := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    rw [←mul_div_assoc,mul_one]
    have p : 0<d := by have := (Finset.mem_Icc.mp hd).1; omega
    exact (le_div_iff₀ (by positivity : 0<(d:ℝ))).mpr (by exact_mod_cast Nat.div_mul_le_self a d)
  have eq : Finset.Icc 1 12=insert 1 D := by decide
  -- For a single available column, the first spacing alone is sharper.
  have pay : (1278/1000)*(c:ℝ)*a-31*c/100-48*a/100 ≤
      ∑ d∈Finset.Icc 1 12,((c/d:ℕ):ℝ)*((a/d:ℕ):ℝ) := by
    by_cases two : 2≤a
    · have t : (2:ℝ)≤a := by exact_mod_cast two
      linarith only [cross c a,t,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) c),
        Nat.cast_nonneg (α:=ℝ) c]
    have one := Finset.single_le_sum (f:=fun d : ℕ => ((c/d:ℕ):ℝ)*((a/d:ℕ):ℝ))
      (fun _ _ => by positivity) (show (1:ℕ)∈Finset.Icc 1 12 by decide)
    rw [Nat.div_one,Nat.div_one] at one
    have t : (a:ℝ)≤1 := by exact_mod_cast (show a≤1 by omega)
    linarith only [one,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) c),
      Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) a]
  unfold gain
  simp only [mul_assoc]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    ←Finset.sum_div,Finset.sum_const,Nat.card_Icc]
  simp only [eq,Finset.sum_insert (by decide : 1∉D),Nat.div_one,Nat.reduceAdd,Nat.reduceSub,
    nsmul_eq_mul,Nat.cast_ofNat] at pay ⊢
  linarith only [sq,upper,pay,mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (Nat.cast_nonneg (α:=ℝ) a),mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) a),
    mul_le_mul_of_nonneg_left r (sq_nonneg (a:ℝ)),sq_nonneg (a:ℝ),
    Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) a]

theorem resource {N c L R : ℕ} (small : c≤790) (cl : c≤L) (lr : L≤R) (rn : R≤N) (hi : N≤1263)
    (lo : 12≤N)
    (e : ℕ→ℕ) (he : ∀d∈Finset.Icc 1 N,(L-c)/d≤e d ∧ e d≤(R-c)/d) :
    ((∑d∈Finset.Icc 1 N,ResourceCount (c/d) ((L-c)/d) ((R-c)/d) (e d) : ℕ) : ℝ)+
      (3/20)*L*((L:ℝ)-c)+c*((L:ℝ)-c)/12≤(R:ℝ)^2/2-K*L^2+315*L/100-(115/100)*c-JointMoment.credit c*c+24-((R:ℝ)-c)/2 := by
  let base (d : ℕ) := ((coprimeRectangle (c/d) ((R-c)/d)).card:ℝ) +
    (UpperTriangle 0 ((R-c)/d)).card
  let fee (d : ℕ) := (4316/10000)*((c/d:ℕ):ℝ)^2+(27/100)*((c/d:ℕ):ℝ)-
    (UpperTriangle 0 (c/d)).card
  let gap (d : ℕ) := if d≤12 then gain (c/d) ((L-c)/d) else 0
  have price (d) (hd : d∈Finset.Icc 1 N) :
      (ResourceCount (c/d) ((L-c)/d) ((R-c)/d) (e d):ℝ)≤base d+fee d-gap d := by
    obtain ⟨low,high⟩ := he d hd
    have cut := resource_frontier_identity (C:=c/d) low high
    rw [←actual_triangle_totient,←actual_triangle_totient] at cut
    have hu := high.trans ((Nat.div_le_self ..).trans ((Nat.sub_le R c).trans (rn.trans hi)))
    have ch := (Nat.div_le_self c d).trans small
    dsimp only [base,fee,gap]
    split
    · linarith only [cut,DescentTriangle.row low hu ch]
    · linarith only [cut,SymmetricSieve.row ch (hu.trans (by decide)),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) (c/d)) (Nat.cast_nonneg (α:=ℝ) ((L-c)/d))]
  have sum := Finset.sum_le_sum price
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib] at sum
  have raw : (∑ d∈Finset.Icc 1 N,base d) =
      (R:ℝ)^2/2-(c:ℝ)^2/2-((R:ℝ)-c)/2 := by
    simpa only [base,Nat.cast_sum,Nat.cast_add] using physical_base_identity (cl.trans lr) rn
  have paid : (∑ d∈Finset.Icc 1 N,fee d) ≤ (1/2-K)*(c:ℝ)^2+(9/5-JointMoment.credit c)*c :=
    JointMoment.moment small (cl.trans (lr.trans rn))
  have charge := first c (L-c)
  have eq : (∑ d∈Finset.Icc 1 N,gap d) = ∑ d∈Finset.Icc 1 12,gain (c/d) ((L-c)/d) := by
    dsimp only [gap]
    rw [←Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_Icc]
    omega
  rw [eq] at sum
  rw [Nat.cast_sub cl] at charge
  rw [Nat.cast_sum]
  unfold K at paid ⊢
  have pos : 0≤(L:ℝ)-c := sub_nonneg.mpr (by exact_mod_cast cl)
  linarith only [sum,raw,paid,charge,show (c:ℝ)≤R by exact_mod_cast cl.trans lr,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) pos,sq_nonneg ((L:ℝ)-c),pos,Nat.cast_nonneg (α:=ℝ) c]

#print axioms resource
end
end JSP233.JointTriangle
