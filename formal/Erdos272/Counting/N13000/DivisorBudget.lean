module

public import Erdos272.Counting.N13000.PrimeCap

@[expose] public section
namespace JSP233.DivisorWindow
open scoped Classical BigOperators
set_option autoImplicit false

abbrev Column := ℕ × List ℕ

/-- Put each denominator with one of its prime factors. -/
def columns : List Column :=
  [(2,[2,4,8,16,32,64]),
   (3,[3,6,9,12,18,24,27,36,48,54,72,81,96]),
   (5,[5,10,15,20,25,30,40,45,50,60,75,80,90]),
   (7,[7,14,21,28,35,42,49,56,63,70,84,98]),
   (11,[11,22,33,44,55,66,77,88,99]),
   (13,[13,26,39,52,65,78,91]),
   (17,[17,34,51,68,85]),
   (19,[19,38,57,76,95]),
   (23,[23,46,69,92]),
   (29,[29,58,87]),
   (31,[31,62,93]),
   (37,[37,74]),
   (41,[41,82]),
   (43,[43,86]),
   (47,[47,94]),
   (53,[53]),
   (59,[59]),
   (61,[61]),
   (67,[67]),
   (71,[71]),
   (73,[73]),
   (79,[79]),
   (83,[83]),
   (89,[89]),
   (97,[97])]

private theorem covers : ∀ q∈List.range' 2 98, q∈columns.flatMap Prod.snd := by
  have ok : (List.range' 2 98).all (fun q => decide (q∈columns.flatMap Prod.snd))=true := by decide +kernel
  simpa using List.all_eq_true.mp ok

private theorem primes (c : Column) (hc : c∈columns) : c.1.Prime ∧ ∀ q∈c.2, c.1∣q := by
  have ok : columns.all (fun c => decide (c.1.Prime) && c.2.all (fun q => decide (c.1∣q)))=true :=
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

def fee (a : ℕ) (c : Column) := (c.2.map fun q => if q<a then count a q else 0).sum

def budget (a t : ℕ) := count a 1+5*t+(columns.map fun c => fee a c-t).sum

/-- At most five columns are active. Charge t once per active column,
and bound any excess over t by the excess for the entire column. -/
theorem charged {d a : ℕ} (pos : 0<d) (small : d<25410) (cap : a≤100) (t : ℕ) :
    (∑ q∈(Finset.Ico 1 a).filter (fun q => q∣d),count a q)≤budget a t := by
  let f (q : ℕ) := if q∣d then (if q<a then count a q else 0) else 0
  let s := (Finset.Ico 1 a).filter fun q => q∣d
  have eq : ∑ q∈s,count a q=∑ q∈s,f q := by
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
      (c.2.map f).sum ≤ (if c.1∈d.primeFactors then t else 0)+(fee a c-t) := by
    have data := primes c hc
    by_cases mem : c.1∈d.primeFactors
    · have each (qs : List ℕ) :
          (qs.map f).sum ≤ (qs.map fun q => if q<a then count a q else 0).sum := by
        induction qs with
        | nil => exact le_rfl
        | cons q qs ih =>
          simp only [List.map_cons,List.sum_cons]
          exact Nat.add_le_add (by unfold f; split <;> omega) ih
      have z : (c.2.map f).sum ≤ fee a c := each _
      rw [ite_eq_left mem]; omega
    · have zero : ∀ q∈c.2, f q=0 := by
        intro q hq
        exact ite_eq_right fun h => mem (Nat.mem_primeFactors.mpr ⟨data.1,dvd_trans (data.2 q hq) h,pos.ne'⟩)
      rw [List.map_congr_left zero]
      simp
  have pay (cs : List Column) (within : ∀ c∈cs, c∈columns) (unique : (cs.map Prod.fst).Nodup) :
      ((cs.flatMap Prod.snd).map f).sum ≤
      ((cs.map Prod.fst).toFinset ∩ d.primeFactors).card*t+(cs.map fun c => fee a c-t).sum := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons,List.nodup_cons] at unique
      have paid := ih (fun r hr => within r (List.mem_cons_of_mem _ hr)) unique.2
      have u := group c (within c (List.mem_cons.mpr (.inl rfl)))
      have fresh : c.1∉(cs.map Prod.fst).toFinset ∩ d.primeFactors := by simp [unique.1]
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.toFinset_cons,List.sum_cons]
      by_cases hit : c.1∈d.primeFactors
      · rw [Finset.insert_inter_of_mem hit,Finset.card_insert_of_notMem fresh,Nat.add_mul,one_mul]
        rw [ite_eq_left hit] at u
        omega
      · rw [Finset.insert_inter_of_notMem hit]
        rw [ite_eq_right hit] at u
        omega
  have bound := pay columns (fun _ h => h) keys
  have active := Nat.mul_le_mul_right t ((Finset.card_le_card
    (Finset.inter_subset_right : (columns.map Prod.fst).toFinset ∩ d.primeFactors ⊆ _)).trans (five pos small))
  have unit : f 1≤count a 1 := by unfold f; split_ifs <;> omega
  apply le_trans eq.le
  apply (cover_sum f sub).trans
  simp only [List.map_cons,List.sum_cons,budget]
  omega

#print axioms charged
end JSP233.DivisorWindow
