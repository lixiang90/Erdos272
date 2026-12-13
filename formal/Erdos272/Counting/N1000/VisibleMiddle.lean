module

public import Erdos272.Counting.N1200.DescentTriangle
public import Erdos272.Counting.N1050.CrowdedTriangle
public import Erdos272.Arithmetic.N2300.ClippedError

@[expose] public section
namespace JSP233.VisibleTriangle
open DescentTriangle (gain)
open CoprimeDensity52 MiddleJoint51 ResourceSymmetry56 LocalizedMiddle208
open GcdResource208 CovarianceScalar213 SymmetricSieve
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem lower (n d : ℕ) (p : 0<d) :
    (n:ℝ)^2*(1/(d:ℝ))^2-2*n*((1/(d:ℝ))-(1/(d:ℝ))^2)≤((n/d:ℕ):ℝ)^2 := by
  have h : (n:ℝ)+1 ≤ (((n/d:ℕ):ℝ)+1)*d := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self (n/d))
  have hd : 0<(d:ℝ) := by positivity
  have a : (n:ℝ)/d+1/d ≤ ((n/d:ℕ):ℝ)+1 := by
    rw [←add_div]; exact (div_le_iff₀ hd).mpr h
  have t := mul_le_mul_of_nonneg_left a (show 0≤(n:ℝ)/d by positivity)
  have z := sq_nonneg (((n/d:ℕ):ℝ)-(n:ℝ)/d)
  field_simp at t z ⊢
  linarith only [t,z]

private theorem half (n : ℕ) : (n:ℝ)≤2*((n/2:ℕ):ℝ)+1 := by
  exact_mod_cast (show n≤2*(n/2)+1 by omega)

/-- The third spacing pays for the c(L-c)/12 cost in the boundary estimate. -/
private theorem cross (c a : ℕ) :
    (5*(c:ℝ)*a-c-a)/4 + ((c:ℝ)*a-2*c-2*a)/9 ≤
      ∑ d∈Finset.Icc 1 18,((c/d:ℕ):ℝ)*((a/d:ℕ):ℝ) := by
  have inc : ({3,1,2} : Finset ℕ)⊆Finset.Icc 1 18 := by decide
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

/-- Keep just the first eighteen terms of the quadratic gain. Their
reciprocal squares already sum to more than 1.59. -/
private theorem first (c a : ℕ) :
    (832/1000)*(c:ℝ)*a+(4565/10000)*(a:ℝ)^2-20*c/100-315*a/100-36 ≤
      ∑ d∈Finset.Icc 1 18,gain (c/d) (a/d) := by
  let D := Finset.Icc 2 18
  have ex : D={2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18} := by decide
  have h : (∑ d∈D,(1:ℝ)/d) ≤ 2496/1000 := by rw [ex]; norm_num
  have r : (5908:ℝ)/10000≤∑ d∈D,((1:ℝ)/d)^2 := by rw [ex]; norm_num
  have sq := Finset.sum_le_sum (s:=D) (fun d hd => lower a d (by have := (Finset.mem_Icc.mp hd).1; omega))
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_sub_distrib] at sq
  have upper : (∑ d∈D,((a/d:ℕ):ℝ))≤(a:ℝ)*∑ d∈D,(1:ℝ)/d := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    rw [←mul_div_assoc,mul_one]
    have p : 0<d := by have := (Finset.mem_Icc.mp hd).1; omega
    exact (le_div_iff₀ (by positivity : 0<(d:ℝ))).mpr (by exact_mod_cast Nat.div_mul_le_self a d)
  have eq : Finset.Icc 1 18=insert 1 D := by decide
  -- For a single available column, the first spacing alone is sharper.
  have pay : (13/10)*(c:ℝ)*a-31*c/100-475*a/1000 ≤
      ∑ d∈Finset.Icc 1 18,((c/d:ℕ):ℝ)*((a/d:ℕ):ℝ) := by
    by_cases two : 3≤a
    · have t : (3:ℝ)≤a := by exact_mod_cast two
      linarith only [cross c a,t,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) c),
        Nat.cast_nonneg (α:=ℝ) c]
    by_cases eq2 : a=2
    · subst a
      have sub : ({1,2}:Finset ℕ)⊆Finset.Icc 1 18 := by decide
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity))
      rw [Finset.sum_pair (by decide : (1:ℕ)≠2)]
      norm_num
      linarith only [half c,Nat.cast_nonneg (α:=ℝ) c]
    have one := Finset.single_le_sum (f:=fun d : ℕ => ((c/d:ℕ):ℝ)*((a/d:ℕ):ℝ))
      (fun _ _ => by positivity) (show (1:ℕ)∈Finset.Icc 1 18 by decide)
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
    mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) a),mul_le_mul_of_nonneg_left r (sq_nonneg (a:ℝ)),sq_nonneg (a:ℝ),
    Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) a]

theorem resource {N c L R : ℕ} (small : c≤790) (cl : c≤L) (lr : L≤R) (rn : R≤N) (hi : N≤1263)
    (lo : 18≤N)
    (e : ℕ→ℕ) (he : ∀d∈Finset.Icc 1 N,(L-c)/d≤e d ∧ e d≤(R-c)/d) :
    ((∑d∈Finset.Icc 1 N,ResourceCount (c/d) ((L-c)/d) ((R-c)/d) (e d) : ℕ) : ℝ)+
      (164/1000)*L*((L:ℝ)-c)+c*((L:ℝ)-c)/12≤(R:ℝ)^2/2-K*L^2+315*L/100-(115/100)*c-CrowdedMoment.credit c*c+39-((R:ℝ)-c)/2 := by
  let base (d : ℕ) := ((coprimeRectangle (c/d) ((R-c)/d)).card:ℝ) +
    (UpperTriangle 0 ((R-c)/d)).card
  let fee (d : ℕ) := (CrowdedMoment.weight (c/d):ℝ)-
    (UpperTriangle 0 (c/d)).card
  let gap (d : ℕ) := if d≤18 then gain (c/d) ((L-c)/d) else 0
  have price (d) (hd : d∈Finset.Icc 1 N) :
      (ResourceCount (c/d) ((L-c)/d) ((R-c)/d) (e d):ℝ)≤base d+fee d-gap d := by
    obtain ⟨low,high⟩ := he d hd
    have cut := resource_frontier_identity (C:=c/d) low high
    rw [←actual_triangle_totient,←actual_triangle_totient] at cut
    have hu := high.trans ((Nat.div_le_self ..).trans ((Nat.sub_le R c).trans (rn.trans hi)))
    have ch := (Nat.div_le_self c d).trans small
    dsimp only [base,fee,gap]
    split
    · linarith only [cut,CrowdedTriangle.row low hu ch]
    · linarith only [cut,CrowdedTriangle.plain hu ch,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) (c/d)) (Nat.cast_nonneg (α:=ℝ) ((L-c)/d))]
  have sum := Finset.sum_le_sum price
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib] at sum
  have raw : (∑ d∈Finset.Icc 1 N,base d) =
      (R:ℝ)^2/2-(c:ℝ)^2/2-((R:ℝ)-c)/2 := by
    simpa only [base,Nat.cast_sum,Nat.cast_add] using physical_base_identity (cl.trans lr) rn
  have paid : (∑ d∈Finset.Icc 1 N,fee d) ≤ (1/2-K)*(c:ℝ)^2+(9/5-CrowdedMoment.credit c)*c+3 :=
    CrowdedMoment.moment small (cl.trans (lr.trans rn))
  have charge := first c (L-c)
  have eq : (∑ d∈Finset.Icc 1 N,gap d) = ∑ d∈Finset.Icc 1 18,gain (c/d) ((L-c)/d) := by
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
end JSP233.VisibleTriangle
