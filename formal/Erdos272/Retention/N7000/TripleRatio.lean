module

public import Erdos272.Retention.N7500.WeightSupply

@[expose] public section
namespace JSP233.TripleSupply
open PrimorialRatio39
set_option autoImplicit false

/-- Adjoining a missing prime of size at most seven improves the
usual five-prime ratio by a factor at least (7/6)/(13/12). -/
private theorem missing {u : ℕ} (hi : u < 30030) (miss : ¬210∣u) :
    32*u ≤ 143*Nat.totient u := by
  obtain ⟨p,pr,small,absent⟩ : ∃ p : ℕ, p.Prime ∧ p≤7 ∧ ¬p∣u := by
    by_cases a : 2∣u
    · by_cases b : 3∣u
      · by_cases c : 5∣u
        · exact ⟨7,by decide,by decide,by omega⟩
        exact ⟨5,by decide,by decide,c⟩
      exact ⟨3,by decide,by decide,b⟩
    exact ⟨2,by decide,by decide,a⟩
  have card : u.primeFactors.card≤5 := (uniform_omega_and_ratio u 5 (by
    norm_num [Primorial, Finset.prod_range_succ, prime_at_seed_nat, SeedPrime]
    exact hi)).1 _ le_rfl
  have out : p∉u.primeFactors := fun h => absent (Nat.dvd_of_mem_primeFactors h)
  have hh := (prime_product_ratio_le (insert p u.primeFactors) (by
    intro i h
    rcases Finset.mem_insert.mp h with rfl|m
    · exact pr
    · exact Nat.prime_of_mem_primeFactors m)).trans
      (ratio_mono (show (insert p u.primeFactors).card ≤ 6 by rw [Finset.card_insert_of_notMem out]; omega))
  rw [Finset.prod_insert out] at hh
  have smallR := real_ratio_antitone pr.two_le small
  have t := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (Nat.totient u))
  rw [←mul_assoc,mul_comm (Nat.totient u:ℝ),mul_assoc,←actual_totient_product_ratio] at t
  have r := (mul_le_mul_of_nonneg_right smallR (Nat.cast_nonneg (α:=ℝ) u)).trans t
  norm_num [Ratio, Finset.prod_range_succ, prime_at_seed_nat, SeedPrime] at r
  exact_mod_cast (show 32*(u:ℝ) ≤ 143*(Nat.totient u:ℝ) by linarith only [r])

private theorem exceptional {u d : ℕ} (hd : 1≤d) (top : d≤3)
    (low : 5110≤d*u) (high : d*u≤5550) (hit : 210∣u) :
    1150+d≤d*Nat.totient u := by
  have base : Nat.totient 210=48 := by
    rw [show 210=2*(3*(5*7)) by decide,Nat.totient_mul (by decide : Nat.Coprime 2 (3*(5*7))),
      Nat.totient_mul (by decide : Nat.Coprime 3 (5*7)),Nat.totient_mul (by decide : Nat.Coprime 5 7),
      Nat.totient_prime (by decide : Nat.Prime 2),Nat.totient_prime (by decide : Nat.Prime 3),
      Nat.totient_prime (by decide : Nat.Prime 5),Nat.totient_prime (by decide : Nat.Prime 7)]
  have a : Nat.totient 2730=576 := by
    rw [show 2730=13*210 by decide,Nat.totient_mul (by decide : Nat.Coprime 13 210),
      Nat.totient_prime (by decide : Nat.Prime 13),base]
  have b : Nat.totient 5460=1152 := by
    rw [show 5460=2*2730 by decide,Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 2)
      (by decide : 2∣2730),a]
  have c : Nat.totient 5250=1200 := by
    rw [show 5250=5*(5*210) by decide,Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 5)
      (by decide : 5∣5*210),Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 5)
      (by decide : 5∣210),base]
  rcases (show d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl
  · rcases (show u=5250 ∨ u=5460 by omega) with rfl|rfl <;> omega
  · have : u=2730 := by omega
    subst u
    omega
  · omega

theorem large_product {N u d L : ℕ} (lo : 7000≤N) (hi : N<7500) (hd : 1≤d)
    (large : 2310*d≤N) (left : 25*L≤4*N) (bound : L≤1150)
    (low : 73*N≤100*(d*u)) (high : d*u≤N) : L+d≤d*Nat.totient u := by
  have top : d≤3 := by omega
  have hu : u<30030 := (Nat.le_mul_of_pos_left u hd).trans_lt (by omega)
  by_cases high' : 5550<d*u
  · have h := Nat.mul_le_mul_left d (CoreSupply94488.medium_totient_ratio hu)
    nlinarith only [high',h,top,bound]
  by_cases h : 210∣u
  · exact (Nat.add_le_add_right bound _).trans (exceptional hd top (by omega) (by omega) h)
  have r := Nat.mul_le_mul_left d (missing hu h)
  nlinarith only [lo,left,r,low,top]

/-- The small prefix is at most one ninth of the endpoint index.
The location of its midpoint leaves room for a coprime number. -/
theorem tiny {m : ℕ} (lo : 9<m) (hi : m<30) :
    ∃ j, m/9<j ∧ j≤m/3+1 ∧ Nat.Coprime j m := by
  have ok : (List.range' 10 20).all (fun u => (List.range (u/3+2)).any
      (fun j => decide (u/9<j ∧ Nat.Coprime j u)))=true := by decide +kernel
  obtain ⟨j,hj,c⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok m
    (by simp only [List.mem_range'_1]; omega))
  have := List.mem_range.mp hj
  exact ⟨j,(of_decide_eq_true c).1,by omega,(of_decide_eq_true c).2⟩

#print axioms large_product
end JSP233.TripleSupply
