module

public import Erdos272.Counting.N10000.SpacingSites

@[expose] public section
namespace JSP233.SpacingWindow
open PowerWindow (Key Column columns levels weight level_mem)
open scoped Classical BigOperators
set_option autoImplicit false

/-- Each available prime power consumes its prime's weight. The product
over all levels is exactly the distance, including repeated prime factors. -/
theorem capacity {d : ℕ} (pos : 0<d) {v : ℕ} (small : d^4<2^(v+1)) :
    ∑ x∈levels d,weight x ≤ v := by
  have eq : ∏ x∈levels d,x.1=d := by
    unfold levels
    rw [Finset.prod_sigma]
    simpa [Finset.prod_const,Nat.card_Icc] using (Nat.prod_primeFactors_pow_factorization pos.ne').symm
  have price : (2:ℕ)^(∑ x∈levels d,weight x) ≤ d^4 := by
    rw [←Finset.prod_pow_eq_pow_sum]
    calc
      _ ≤ ∏ x∈levels d,x.1^4 := by
        apply Finset.prod_le_prod
        intro x hx
        have h := Nat.prime_of_mem_primeFactors (Finset.mem_sigma.mp hx).1
        exact Nat.pow_log_le_self _ (pow_ne_zero _ h.ne_zero)
      _ = _ := by rw [Finset.prod_pow,eq]
  by_contra! large
  exact (not_le_of_gt small) ((Nat.pow_le_pow_right (by decide : 0<2) large).trans price)

private theorem covers : ∀ q∈List.range' 2 98, q∈columns.flatMap Prod.snd := by
  have ok : (List.range' 2 98).all (fun q => decide (q∈columns.flatMap Prod.snd))=true := by decide +kernel
  simpa using List.all_eq_true.mp ok

private theorem primes (c : Column) (hc : c∈columns) : c.1.1.Prime ∧ 1≤c.1.2 ∧ ∀ q∈c.2, c.1.1^c.1.2∣q := by
  have ok : columns.all (fun c => decide (c.1.1.Prime) && (decide (1≤c.1.2) && c.2.all (fun q => decide (c.1.1^c.1.2∣q))))=true :=
    by decide +kernel
  simpa using List.all_eq_true.mp ok c hc

private theorem keys : (columns.map Prod.fst).Nodup := by decide +kernel

private theorem cover_sum (f : ℕ → ℕ) {s : Finset ℕ} {xs : List ℕ}
    (cover : ∀ q∈s, q∈xs) : ∑ q∈s,f q ≤ (xs.map f).sum := by
  induction xs generalizing s with
  | nil =>
    have e : s=∅ := Finset.eq_empty_of_forall_notMem (fun q h => by simpa using cover q h)
    simp [e]
  | cons x xs ih =>
    have sub : ∀ q∈s.erase x, q∈xs := fun q h =>
      (List.mem_cons.mp (cover q (Finset.mem_of_mem_erase h))).resolve_left (Finset.mem_erase.mp h).1
    simp only [List.map_cons,List.sum_cons]
    have paid := ih sub
    by_cases mem : x∈s
    · rw [←Finset.add_sum_erase _ _ mem]
      exact Nat.add_le_add_left paid _
    · rw [Finset.erase_eq_of_notMem mem] at paid
      omega

def fee (a l : ℕ) (c : Column) := (c.2.map fun q => if q<a then limit a l q else 0).sum

def budget (a l v t : ℕ) := limit a l 1+v*t+(columns.map fun c => fee a l c-weight c.1*t).sum

/-- Charge each active column in proportion to the prime it consumes,
and pay the excess for every column, active or not. -/
theorem charged {d a v l : ℕ} (pos : 0<d) (small : d^4<2^(v+1)) (cap : a≤100) (t : ℕ) :
    (∑ q∈(Finset.Ico 1 a).filter (fun q => q∣d),limit a l q)≤budget a l v t := by
  let f (q : ℕ) := if q∣d then (if q<a then limit a l q else 0) else 0
  let s := (Finset.Ico 1 a).filter fun q => q∣d
  have eq : ∑ q∈s,limit a l q=∑ q∈s,f q := by
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨mem,dvd⟩ := Finset.mem_filter.mp hq
    simp only [f,ite_eq_left dvd,ite_eq_left (Finset.mem_Ico.mp mem).2]
  have sub : ∀ q∈s, q∈1::columns.flatMap Prod.snd := by
    intro q hq
    obtain ⟨l,r⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1
    apply List.mem_cons.mpr
    exact or_iff_not_imp_left.mpr fun h => covers q (by rw [List.mem_range'_1]; omega)
  have group (c : Column) (hc : c∈columns) :
      (c.2.map f).sum ≤ (if c.1∈levels d then weight c.1*t else 0)+(fee a l c-weight c.1*t) := by
    have data := primes c hc
    by_cases mem : c.1∈levels d
    · have each (qs : List ℕ) :
          (qs.map f).sum ≤ (qs.map fun q => if q<a then limit a l q else 0).sum := by
        induction qs with
        | nil => exact le_rfl
        | cons q qs ih =>
          simp only [List.map_cons,List.sum_cons]
          exact Nat.add_le_add (by unfold f; split <;> omega) ih
      have z : (c.2.map f).sum ≤ fee a l c := each _
      rw [ite_eq_left mem]; omega
    · have zero : ∀ q∈c.2, f q=0 := by
        intro q hq
        exact ite_eq_right fun h => mem (level_mem pos data.1 data.2.1 (dvd_trans (data.2.2 q hq) h))
      rw [List.map_congr_left zero]
      simp
  have pay (cs : List Column) (within : ∀ c∈cs, c∈columns) (unique : (cs.map Prod.fst).Nodup) :
      ((cs.flatMap Prod.snd).map f).sum ≤
      (∑ x∈(cs.map Prod.fst).toFinset ∩ levels d,weight x)*t+(cs.map fun c => fee a l c-weight c.1*t).sum := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons,List.nodup_cons] at unique
      have paid := ih (fun r hr => within r (List.mem_cons_of_mem _ hr)) unique.2
      have u := group c (within c (List.mem_cons.mpr (.inl rfl)))
      have fresh : c.1∉(cs.map Prod.fst).toFinset ∩ levels d := by simp [unique.1]
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.toFinset_cons,List.sum_cons]
      by_cases hit : c.1∈levels d
      · rw [Finset.insert_inter_of_mem hit,Finset.sum_insert fresh,Nat.add_mul]
        rw [ite_eq_left hit] at u
        omega
      · rw [Finset.insert_inter_of_notMem hit]
        rw [ite_eq_right hit] at u
        omega
  have bound := pay columns (fun _ h => h) keys
  have active := Nat.mul_le_mul_right t ((Finset.sum_le_sum_of_subset
    (f:=weight) (Finset.inter_subset_right : (columns.map Prod.fst).toFinset ∩ levels d ⊆ _)).trans
    (capacity pos small))
  have unit : f 1≤limit a l 1 := by unfold f; split_ifs <;> omega
  apply le_trans eq.le
  apply (cover_sum f sub).trans
  simp only [List.map_cons,List.sum_cons,budget]
  omega

#print axioms charged
end JSP233.SpacingWindow
