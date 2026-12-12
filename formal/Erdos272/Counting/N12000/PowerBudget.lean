module

public import Erdos272.Counting.N12000.PowerCap

@[expose] public section
namespace JSP233.PowerWindow
open DivisorWindow (count)
open scoped Classical BigOperators
set_option autoImplicit false

abbrev Column := Key × List ℕ

/-- Put each denominator with its largest prime power. -/
def columns : List Column :=
  [(⟨2,1⟩,[2]),
   (⟨3,1⟩,[3,6]),
   (⟨2,2⟩,[4,12]),
   (⟨5,1⟩,[5,10,15,20,30,60]),
   (⟨7,1⟩,[7,14,21,28,35,42,70,84]),
   (⟨2,3⟩,[8,24,40,56]),
   (⟨3,2⟩,[9,18,36,45,63,72,90]),
   (⟨11,1⟩,[11,22,33,44,55,66,77,88,99]),
   (⟨13,1⟩,[13,26,39,52,65,78,91]),
   (⟨2,4⟩,[16,48,80]),
   (⟨17,1⟩,[17,34,51,68,85]),
   (⟨19,1⟩,[19,38,57,76,95]),
   (⟨23,1⟩,[23,46,69,92]),
   (⟨5,2⟩,[25,50,75]),
   (⟨3,3⟩,[27,54]),
   (⟨29,1⟩,[29,58,87]),
   (⟨31,1⟩,[31,62,93]),
   (⟨2,5⟩,[32,96]),
   (⟨37,1⟩,[37,74]),
   (⟨41,1⟩,[41,82]),
   (⟨43,1⟩,[43,86]),
   (⟨47,1⟩,[47,94]),
   (⟨7,2⟩,[49,98]),
   (⟨53,1⟩,[53]),
   (⟨59,1⟩,[59]),
   (⟨61,1⟩,[61]),
   (⟨2,6⟩,[64]),
   (⟨67,1⟩,[67]),
   (⟨71,1⟩,[71]),
   (⟨73,1⟩,[73]),
   (⟨79,1⟩,[79]),
   (⟨3,4⟩,[81]),
   (⟨83,1⟩,[83]),
   (⟨89,1⟩,[89]),
   (⟨97,1⟩,[97])]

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

def fee (a : ℕ) (c : Column) := (c.2.map fun q => if q<a then count a q else 0).sum

def budget (a t : ℕ) := count a 1+54*t+(columns.map fun c => fee a c-weight c.1*t).sum

/-- Charge each active column in proportion to the prime it consumes,
and pay the excess for every column, active or not. -/
theorem charged {d a : ℕ} (pos : 0<d) (small : d≤13000) (cap : a≤100) (t : ℕ) :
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
      (c.2.map f).sum ≤ (if c.1∈levels d then weight c.1*t else 0)+(fee a c-weight c.1*t) := by
    have data := primes c hc
    by_cases mem : c.1∈levels d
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
        exact ite_eq_right fun h => mem (level_mem pos data.1 data.2.1 (dvd_trans (data.2.2 q hq) h))
      rw [List.map_congr_left zero]
      simp
  have pay (cs : List Column) (within : ∀ c∈cs, c∈columns) (unique : (cs.map Prod.fst).Nodup) :
      ((cs.flatMap Prod.snd).map f).sum ≤
      (∑ x∈(cs.map Prod.fst).toFinset ∩ levels d,weight x)*t+(cs.map fun c => fee a c-weight c.1*t).sum := by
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
  have unit : f 1≤count a 1 := by unfold f; split_ifs <;> omega
  apply le_trans eq.le
  apply (cover_sum f sub).trans
  simp only [List.map_cons,List.sum_cons,budget]
  omega

#print axioms charged
end JSP233.PowerWindow
