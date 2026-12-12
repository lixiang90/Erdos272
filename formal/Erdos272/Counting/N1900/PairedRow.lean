module

public import Erdos272.Arithmetic.N2100.ExclusiveError

@[expose] public section
namespace JSP233.PairedRow
open CoprimeDensity52 TotientRows208 EndpointEval131
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

open ArithmeticFunction (moebius)
def odds (i : ℕ) := i.divisors.filter fun d => ¬2∣d
def skipped (i : ℕ) : ℝ := if 2∣i then ((i/2).divisors.card:ℝ)-1 else 0

private theorem even_sum {i : ℕ} (hi : 2≤ i) (he : 2∣i) (f : ℕ → ℝ) :
    (∑ d∈ i.divisors,f d)=(∑ d∈(i/2).divisors,f (2*d))+∑ d∈ odds i,f d := by
  have half := Nat.mul_div_cancel' he
  unfold odds
  rw [←Finset.sum_filter_add_sum_filter_not i.divisors (fun d=>2∣d) f]
  congr 1
  symm
  refine Finset.sum_bij' (fun d _ => 2*d) (fun d _ => d/2) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    have b := Nat.mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors hd)
    rw [half] at b
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨b,by omega⟩,dvd_mul_right _ _⟩
  · intro d hd
    obtain ⟨dv,e⟩ := Finset.mem_filter.mp hd
    have b := Nat.dvd_of_mem_divisors dv
    rw [←Nat.mul_div_cancel' e,←half] at b
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) b,by omega⟩
  · intro d _; omega
  · intro d hd; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
  · intros; rfl

private theorem counts {i : ℕ} (hi : 2≤ i) (he : 2∣i) :
    (i.divisors.card:ℝ) = skipped i+1+(odds i).card := by
  simpa [skipped,he] using even_sum hi he (fun _=>1)

private theorem one {i : ℕ} (hi : 2≤ i) : 1∈ odds i :=
  Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (by omega),by decide⟩

/-- In an even row combine the summands at d and 2d. The remaining
multiples of four have zero Möbius coefficient. -/
private theorem paired {i : ℕ} (hi : 2≤ i) (he : 2∣i) (f : ℕ → ℝ) :
    (∑ d∈ i.divisors,(moebius d:ℝ)*f d)=
      ∑ d∈ odds i,(moebius d:ℝ)*(f d-f (2*d)) := by
  have eq : odds (i/2)=odds i := by
    ext d
    simp only [odds,Finset.mem_filter,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨dv,_⟩,odd⟩
      exact ⟨⟨dvd_trans dv (Nat.div_dvd_of_dvd he),by omega⟩,odd⟩
    · rintro ⟨⟨dv,_⟩,odd⟩
      have cop : d.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr odd).symm
      rw [←Nat.mul_div_cancel' he] at dv
      exact ⟨⟨cop.dvd_of_dvd_mul_left dv,by omega⟩,odd⟩
  have even : (∑ d∈(i/2).divisors,(moebius (2*d):ℝ)*f (2*d))=
      -(∑ d∈ odds i,(moebius d:ℝ)*f (2*d)) := by
    rw [←eq,←Finset.sum_neg_distrib,←Finset.sum_filter_add_sum_filter_not (i/2).divisors
      (fun d=>2∣d) (fun d=>(moebius (2*d):ℝ)*f (2*d))]
    have zero : (∑ d∈(i/2).divisors.filter (fun d=>2∣d),(moebius (2*d):ℝ)*f (2*d))=0 := by
      apply Finset.sum_eq_zero
      intro d hd
      have no : ¬ Squarefree (2*d) := by
        intro sq
        have u := sq 2 (Nat.mul_dvd_mul_left 2 (Finset.mem_filter.mp hd).2)
        have := Nat.isUnit_iff.mp u
        omega
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree no]
    rw [zero,zero_add]
    apply Finset.sum_congr rfl
    intro d hd
    have cop := Nat.prime_two.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hd).2
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime cop,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    push_cast
    ring
  rw [even_sum hi he (fun d=>(moebius d:ℝ)*f d),even]
  simp only [mul_sub,Finset.sum_sub_distrib]
  ring

/-- The number of odd multiples of d differs from e/(2d) by at most
one half. For d=1 the difference is nonnegative. -/
private theorem rounding (e : ℕ) {d : ℕ} (hd : 0<d) :
    (moebius d:ℝ)*((e:ℝ)/d-(e:ℝ)/((2*d:ℕ):ℝ)) - 1/2 +
      (if d=1 then (1:ℝ)/2 else 0) ≤
    (moebius d:ℝ)*(((e/d:ℕ):ℝ)-((e/(2*d):ℕ):ℝ)) := by
  have h := TotientFloor29.nat_div_bounds e d hd
  have h₁ : 2*((e/(2*d):ℕ):ℝ)≤((e/d:ℕ):ℝ) := by
    exact_mod_cast (show 2*(e/(2*d))≤e/d by rw [mul_comm 2 d,←Nat.div_div_eq_div_mul]; omega)
  have h₂ : ((e/d:ℕ):ℝ)≤2*((e/(2*d):ℕ):ℝ)+1 := by
    exact_mod_cast (show e/d≤2*(e/(2*d))+1 by rw [mul_comm 2 d,←Nat.div_div_eq_div_mul]; omega)
  have eq : (e:ℝ)/((2*d:ℕ):ℝ)=(e:ℝ)/d/2 := by push_cast; ring
  rw [eq]
  by_cases unit : d=1
  · subst d
    norm_num at h₁ ⊢
    linarith only [h₁]
  rw [ite_eq_right unit]
  rcases ArithmeticFunction.moebius_eq_or d with hμ|hμ|hμ <;>
    rw [hμ] <;> norm_num <;> linarith only [h.1,h.2,h₁,h₂]

theorem row_lower {i : ℕ} (hi : 2 ≤ i) (e : ℕ) :
    (e : ℝ) * (Nat.totient i : ℝ) / i - (i.divisors.card : ℝ) / 2 + 1 + skipped i / 2 ≤
      (Row i e).card := by
  by_cases he : 2∣i
  swap
  · simpa [skipped,he] using actual_row_lower hi e
  have ip : 0 < i := by omega
  have hmain : (∑ d∈ i.divisors, (moebius d:ℝ)*((e:ℝ)/d))=(e:ℝ)*i.totient/i := by
    rw [mul_div_assoc,TotientFloor29.normalized_totient_identity i ip,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [paired hi he (fun d=>(e:ℝ)/d)] at hmain
  rw [actual_row_moebius ip e,paired hi he (fun d=>((e/d:ℕ):ℝ))]
  have t := Finset.sum_le_sum (s:=odds i) (fun d hd=>
    rounding e (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1))
  have single : (∑ d∈ odds i,if d=1 then (1:ℝ)/2 else 0)=1/2 := by simp [one hi]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hmain,single,Finset.sum_const,nsmul_eq_mul] at t
  linarith only [t,counts hi he]

private theorem positive {n : ℕ} (h : 2≤n) : (0:ℝ)≤(n.divisors.card:ℝ)/2-1 := by
  have inc : ({1,n}:Finset ℕ)⊆n.divisors := by
    intro d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with hd|hd <;> subst d <;> simp [show n≠0 by omega]
  have t := Finset.card_le_card inc
  rw [Finset.card_pair (by omega : 1≠n)] at t
  linarith only [show (2:ℝ)≤n.divisors.card by exact_mod_cast t]

def error (n : ℕ) := ∑ i∈Finset.Icc 2 n, ((i.divisors.card:ℝ)/2-1-skipped i/2)

theorem mono {a b : ℕ} (ab : a≤b) : error a≤error b := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right ab)
  intro i h _
  have hi := (Finset.mem_Icc.mp h).1
  by_cases he : 2∣i
  · have one' : (1:ℝ)≤(odds i).card := by exact_mod_cast (show 1≤(odds i).card from Finset.card_pos.mpr ⟨1,one hi⟩)
    linarith only [counts hi he,one']
  simpa [skipped,he] using positive hi

theorem identity {n : ℕ} (pos : 1≤n) :
    2*error n=(d1Eval n:ℝ)+1-2*n-d1Eval (n/2)+((n/2:ℕ):ℝ) := by
  have first (u : ℕ) : (d1Eval u:ℝ)=∑ i∈Finset.Icc 1 u,(i.divisors.card:ℝ) := by
    rw [d1Eval_sound,←first_moment_eq,Nat.cast_sum]
  have drop : (∑ i∈Finset.Icc 2 n,skipped i)=(d1Eval (n/2):ℝ)-((n/2:ℕ):ℝ) := by
    have eq : (∑ i∈Finset.Icc 1 (n/2),((i.divisors.card:ℝ)-1))=(d1Eval (n/2):ℝ)-((n/2:ℕ):ℝ) := by
      simp [first,Finset.sum_sub_distrib,Nat.card_Icc]
    rw [←eq]
    simp only [skipped,←Finset.sum_filter]
    refine Finset.sum_bij' (fun i _ => i/2) (fun j _ => 2*j) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter,Finset.mem_Icc] at hi ⊢; omega
    · intro j hj; simp only [Finset.mem_filter,Finset.mem_Icc] at hj ⊢; omega
    · intro i hi; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hi).2
    · intro j _; omega
    · intro i _; rfl
  rw [error,Finset.sum_sub_distrib,←Finset.sum_div,drop]
  have q := row_error_identity pos
  rw [←first] at q
  unfold RowError at q
  linarith only [q]

theorem rectangle_row_lower (C e : ℕ) :
    (e : ℝ) * TotientMass C - error C ≤ (coprimeRectangle C e).card := by
  have hrow : ∀ i ∈ Finset.Icc 1 C,
      (e : ℝ) * (Nat.totient i : ℝ) / i -
        (if i = 1 then 0 else (i.divisors.card : ℝ) / 2 - 1 - skipped i / 2) ≤ (Row i e).card := by
    intro i hi
    by_cases hi1 : i = 1
    · subst i
      simp [Row]
    · rw [ite_eq_right hi1]
      have hh := row_lower (i := i) (by have hh := (Finset.mem_Icc.mp hi).1; omega) e
      linarith only [hh]
  have hs := Finset.sum_le_sum hrow
  rw [Finset.sum_sub_distrib] at hs
  have hmain : (∑ i ∈ Finset.Icc 1 C, (e : ℝ) * (Nat.totient i : ℝ) / i) =
      (e : ℝ) * TotientMass C := by simp only [TotientMass, Finset.mul_sum, mul_div_assoc]
  have herr : (∑ i ∈ Finset.Icc 1 C,
      if i = 1 then (0 : ℝ) else (i.divisors.card : ℝ) / 2 - 1 - skipped i / 2) = error C := by
    by_cases hC : C = 0
    · subst C
      norm_num [error]
    · have hi : Finset.Icc 1 C = insert 1 (Finset.Icc 2 C) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hi, Finset.sum_insert (by simp)]
      simp only [ite_true, zero_add, error]
      apply Finset.sum_congr rfl
      intro i hi
      rw [ite_eq_right (by have hh := (Finset.mem_Icc.mp hi).1; omega)]
  rw [hmain, herr, ← actual_rectangle_rows] at hs
  exact hs

#print axioms rectangle_row_lower
#print axioms identity
end
end JSP233.PairedRow
