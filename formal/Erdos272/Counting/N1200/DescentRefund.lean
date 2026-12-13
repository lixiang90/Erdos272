module

public import Erdos272.Counting.N1200.DescentClass
public import Erdos272.Arithmetic.N20258.PopulationFees20258

@[expose] public section
namespace JSP233.DescentCoset
open SplitWindow (pivot_bound loss discount count)
open StarCompletion APGeometry APCount41 SourceBridge208 FarCapacity112
open CoverWindow (zone zone_sub zone_segment zone_area outside)
open scoped Classical BigOperators
set_option autoImplicit false

open DoubleWindow (Pivot single)
open StrideWindow ConcentratedPopulation20258

open PopulationFees20258 CappedQuotients20258

def triangle (t : ℕ) := t*(t-1)/2

private theorem tail (u d : ℕ) :
    (∑ j∈Finset.Icc 1 d,(u-j))+triangle (u-d)=triangle u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (by omega),Nat.add_assoc,←ih]
    congr 1
    by_cases more : d<u
    · have e : u-d=u-(d+1)+1 := by omega
      unfold triangle
      rw [←Nat.choose_two_right,←Nat.choose_two_right,e]
      simpa [Nat.add_comm] using (Nat.choose_succ_succ (u-(d+1)) 1).symm
    · rw [Nat.sub_eq_zero_of_le (by omega : u≤d+1),Nat.sub_eq_zero_of_le (by omega : u≤d)]
      simp

def saving (n a k top : ℕ) :=
  let p := tabulate (n-1) 225
  let u := n/(a+1)
  k*k*(triangle (u-second n a k)-triangle (u-(n-1)/a)) +
    k*(reward a k top*(cappedWith p ((n-1)/a) top k-cappedWith p (second n a k) top k))

theorem sum_extra {n a k top : ℕ} (pos : 0<a) (cap : k+1≤top) :
    saving n a k top=∑ d∈Finset.Icc 1 ((n-1)/a),extra n a k top d := by
  let D := Finset.Icc 1 ((n-1)/a)
  let E := second n a k
  let f := fun d => min top ((n-1)/d+1+k)
  have short : E≤(n-1)/a := Nat.div_le_div_left (by have := min_le_right k (a/2); omega) pos
  have eq : D.filter (fun d => d≤E)=Finset.Icc 1 E := by
    ext d; simp only [D,Finset.mem_filter,Finset.mem_Icc]; omega
  have parts := Finset.sum_filter_add_sum_filter_not D (fun d => d≤E) f
  rw [eq] at parts
  have diff : (∑ d∈D.filter (fun d => ¬d≤E),f d)=
      cappedWith (tabulate (n-1) 225) ((n-1)/a) top k-cappedWith (tabulate (n-1) 225) E top k := by
    have e (m : ℕ) : cappedWith (tabulate (n-1) 225) m top k=capped (n-1) m top k := by
      simp only [cappedWith,capped,Prefix.correct]
    rw [e,e,←sum_sizes cap,←sum_sizes cap]
    change _=(∑ d∈D,f d)-(∑ d∈Finset.Icc 1 E,f d)
    rw [←parts,Nat.add_sub_cancel_left]
  let u := n/(a+1)
  have cut := Finset.sum_filter_add_sum_filter_not D (fun d => d≤E) (fun d => u-d)
  rw [eq] at cut
  have span : (∑ d∈D.filter (fun d => ¬d≤E),(u-d))=triangle (u-E)-triangle (u-(n-1)/a) := by
    have full : (∑ j∈D,(u-j))+triangle (u-(n-1)/a)=triangle u := tail u _
    have first := tail u E
    omega
  have pt (d : ℕ) : extra n a k top d=
      if ¬d≤E then k*k*(u-d)+k*(reward a k top*f d) else 0 := by
    simp only [extra,E,f,u,ite_not,Nat.add_comm]
  simp_rw [pt]
  rw [←Finset.sum_filter,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,span,diff]
  rfl

#print axioms sum_extra
end JSP233.DescentCoset
