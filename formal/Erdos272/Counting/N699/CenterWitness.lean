module

public import Erdos272.Counting.N900.ReachWitness
public import Erdos272.Arithmetic.CompletePool126
public import Erdos272.Arithmetic.EndpointEval131
public import Erdos272.Arithmetic.PairHyperbolaExact131
public import Erdos272.Arithmetic.PrefixSuper127

@[expose] public section
namespace JSP233.CenterWitness
open StarCompletion LongTerminal35 RestrictedWitness44 WitnessInterval43 ReachWitness
open SimplexMoment57 EndpointEval131 PairHyperbolaExact131 PrefixSuper127
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 2400

def comparable (n : ℕ) := ∑ d∈n.divisors,d.divisors.card

/-- Counting both orientations of divisibility counts the diagonal twice. -/
private theorem identity (n : ℕ) :
    (unlinked n).card+2*comparable n=n.divisors.card^2+n.divisors.card := by
  let A := n.divisors
  let B := A ×ˢ A
  have count : (∑ p∈B,if p.1∣p.2 then 1 else 0)=comparable n := by
    unfold B comparable
    rw [Finset.sum_product_right]
    apply Finset.sum_congr rfl
    intro d hd
    have eq : A.filter (fun i => i∣d)=d.divisors := by
      ext i
      rw [Finset.mem_filter]
      have m := Nat.mem_divisors.mp hd
      have pos := (Nat.pos_of_mem_divisors hd).ne'
      constructor
      · exact fun h => Nat.mem_divisors.mpr ⟨h.2,pos⟩
      · intro hi
        have h := Nat.mem_divisors.mp hi
        exact ⟨Nat.mem_divisors.mpr ⟨dvd_trans h.1 m.1,m.2⟩,h.1⟩
    simp only [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_one,eq]
  have reverse : (∑ p∈B,if p.2∣p.1 then 1 else 0)=comparable n := by
    rw [←count]
    unfold B
    rw [Finset.sum_product,Finset.sum_product_right]
  have diag : (∑ p∈B,if p.1=p.2 then 1 else 0)=A.card := by
    unfold B
    rw [Finset.sum_product]
    simp
  have total : (∑ p∈B,((if ¬p.1∣p.2 ∧ ¬p.2∣p.1 then 1 else 0)+
      (if p.1∣p.2 then 1 else 0)+(if p.2∣p.1 then 1 else 0))) =
      ∑ p∈B,(1+(if p.1=p.2 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    rintro ⟨d,e⟩ _
    by_cases equal : d=e
    · simp [equal]
    have no : ¬(d∣e ∧ e∣d) := fun h => equal (Nat.dvd_antisymm h.1 h.2)
    simp only [equal]
    split_ifs <;> first | rfl | tauto
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,count,reverse,Finset.sum_add_distrib,diag,
    ←Finset.sum_filter,Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at total
  have size : B.card=A.card^2 := by simp [B,pow_two]
  rw [size] at total
  rw [two_mul,←Nat.add_assoc]
  exact total

private def box (m : ℕ) :=
  ((Finset.Icc 1 m) ×ˢ (Finset.Icc 1 m)).filter fun p => ¬p.1∣p.2 ∧ ¬p.2∣p.1

private theorem fixed_box {a m : ℕ} (le : a≤m) :
    (∑ n∈Finset.Icc 1 a,(unlinked n).card) =
      ∑ p∈box m,a/Nat.lcm p.1 p.2 := by
  have eq (n) (hn : n∈Finset.Icc 1 a) :
      unlinked n=(box m).filter fun p => Nat.lcm p.1 p.2∣n := by
    unfold unlinked box
    have h := divisor_pairs_common m n (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hn).1,(Finset.mem_Icc.mp hn).2.trans le⟩)
    rw [←Finset.product_eq_sprod,h]
    ext p
    simp only [Finset.mem_filter]
    tauto
  calc
    _ = ∑ n∈Finset.Icc 1 a, ((box m).filter fun p => Nat.lcm p.1 p.2∣n).card :=
      Finset.sum_congr rfl (fun n hn => congrArg Finset.card (eq n hn))
    _ = ∑ p∈box m, ((Finset.Icc 1 a).filter fun n => Nat.lcm p.1 p.2∣n).card := by
      simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
      rw [Finset.sum_comm]
    _ = _ := by simp only [multiples_card]

private theorem combine (a b : ℕ) :
    (∑ n∈Finset.Icc 1 a,(unlinked n).card)+(∑ n∈Finset.Icc 1 b,(unlinked n).card) ≤
      ∑ n∈Finset.Icc 1 (a+b),(unlinked n).card := by
  rw [fixed_box (m:=a+b) (by omega),fixed_box (a:=b) (m:=a+b) (by omega),
    fixed_box (a:=a+b) le_rfl,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => Nat.div_add_div_le_add_div ..

def cut (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => cut n j+d1Eval (n/(j+1))

private theorem truncated (n k : ℕ) :
    cut n k = ∑ d∈Finset.Icc 1 n,d.divisors.card*min k (n/d) := by
  induction k with
  | zero => simp [cut]
  | succ k ih =>
    rw [cut,ih,d1Eval_sound,←first_moment_eq]
    have eq : Finset.Icc 1 (n/(k+1))=(Finset.Icc 1 n).filter (fun d => d≤n/(k+1)) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_Icc]
      have := Nat.div_le_self n (k+1)
      omega
    rw [eq,Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    have dp := (Finset.mem_Icc.mp hd).1
    have iff : d≤n/(k+1) ↔ k+1≤n/d := by
      rw [Nat.le_div_iff_mul_le (by omega : 0<k+1),Nat.le_div_iff_mul_le dp,Nat.mul_comm]
    rw [if_congr iff rfl rfl]
    split
    · next h => rw [min_eq_left h,min_eq_left (by omega : k≤n/d),Nat.mul_succ]
    · next h => rw [min_eq_right (by omega : n/d≤k),min_eq_right (by omega : n/d≤k+1),add_zero]

/-- Keep both arms of the divisor hyperbola. When k is the square
root rounded down, the omitted part on the second arm is zero. -/
def arms (n k : ℕ) := cut n k + ∑ d∈Finset.Icc 1 k,tauEval d*(n/d-k)

private theorem lower (n k : ℕ) (le : k≤n) : arms n k≤∑ i∈Finset.Icc 1 n,comparable i := by
  unfold arms
  rw [truncated]
  calc
    _ ≤ (∑ d∈Finset.Icc 1 n,d.divisors.card*min k (n/d))+
        ∑ d∈Finset.Icc 1 n,tauEval d*(n/d-k) :=
      Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc le_rfl le)) _
    _ = ∑ d∈Finset.Icc 1 n,d.divisors.card*(n/d) := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      rw [tauEval_sound,←Nat.mul_add,show min k (n/d)+(n/d-k)=n/d by omega]
    _ = ∑ d∈Finset.Icc 1 n,∑ i∈Finset.Icc 1 n,if d∣i then d.divisors.card else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,multiples_card,Nat.mul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [←Finset.sum_filter,←divisors_common n i hi]
      rfl

private theorem exactD (n : ℕ) : d3Eval n = DivCount 3 n := by
  have h := actual_pair_hyperbola_exact_sqrt n
  unfold PairHyperbola131.Z PairHyperbola131.T at h
  unfold d3Eval
  rw [d1Eval_sound,zEval_eq]
  omega

private theorem window {N k : ℕ} {c : ℤ} (hi : N-1≤k) (hc : c∈Ground N) (coeff : 27≤k)
    (test : d3Eval k+d3Eval (k/36)≤47650+d3Eval (k/4)+d3Eval (k/9))
    (firstCost : d1Eval k≤4744) (win : 18953≤arms k 27) :
    fee (Ground N) c≤16732 := by
  let a := c.toNat-1
  let b := N-c.toNat
  have le : a+b≤k := by have := (mem_ground N c).mp hc;unfold a b;omega
  have bounds (f : ℕ → ℕ) (z : f 0=0) (super :
      (∑ i∈Finset.Icc 1 a,f i)+(∑ i∈Finset.Icc 1 b,f i)≤∑ i∈Finset.Icc 1 (a+b),f i) :
      (∑ d∈Ground N,f (Distance c d)) ≤ ∑ i∈Finset.Icc 1 k,f i := by
    have split := TwoSidedMoment62.actual_distance_sum_split hc (fun d => (f d:ℝ)) (by simp [z])
    have eq : (∑ d∈Ground N,f (Distance c d))=(∑ i∈Finset.Icc 1 a,f i)+∑ i∈Finset.Icc 1 b,f i := by
      exact_mod_cast split
    exact eq.le.trans (super.trans (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc le_rfl le)))
  have first := bounds (fun i => i.divisors.card) (by simp) (actual_first_moment_superadditive a b)
  have second := bounds (fun i => (unlinked i).card) (by simp [unlinked]) (combine a b)
  have pair := Finset.sum_congr (rfl : Finset.Icc 1 k=Finset.Icc 1 (k:ℕ)) (fun i _ => identity i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at pair
  rw [d1Eval_sound,←first_moment_eq] at firstCost
  rw [exactD,exactD,exactD,exactD] at test
  have := CompletePool126.actual_divisor_second_moment_full_two_three_nat k
  have three := lower k 27 coeff
  unfold fee
  omega

/-- A single prefix calculation for all roots and all N in the window. -/
theorem budget {N : ℕ} {c : ℤ} (hi : N≤706) (hc : c∈Ground N) : fee (Ground N) c≤16732 := by
  exact window (k:=705) (by omega) hc (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms budget
end
end JSP233.CenterWitness
