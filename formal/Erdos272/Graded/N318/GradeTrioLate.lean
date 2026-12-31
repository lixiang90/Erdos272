module

public import Erdos272.Graded.N339.GradeCentreProbe
public import Erdos272.Graded.N318.GradeTrioHeight

@[expose] public section
namespace JSP233.GradeTrio
open GradeCentre (certify test)
open GradeGaps (Rates cells)
open PrefixCharge (safe)
open RowWindow (Row)
set_option autoImplicit false
set_option maxHeartbeats 1700000

def next (E s m k h : ℕ) (ρ : Rates) (rs ts : List Row) (ys : List ℕ) (n : ℕ) :=
  test E s m m (m-1) (m+1) k h ρ (short m) rs ts ys n &&
  test E s m m m (m+1) k h ρ (full m) rs ts ys n

theorem lift {E s a b m k h : ℕ} {ρ : Rates} (rs ts : List Row) (ys ns : List ℕ)
    (bounds : 290≤a ∧ b≤399 ∧ 7≤m ∧ 7≤k ∧ k≤m+1 ∧ (b+1)/2≤h ∧ s+2≤a)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (locals : GradeGaps.short E ρ rs ts k (m+1) h (m-1-1) ys=true)
    (cells : cells E (rs++ts) (m+1) h ρ 2 ns=true)
    (tab : (List.range' a (b+1-a)).all (next E s m k h ρ rs ts ys)=true) :
    Later a b m := by
  simp only [List.all_eq_true,next,Bool.and_eq_true] at tab
  refine ⟨certify (s:=s) (t:=m-1) (high:=b) rs ts ns k ys (by omega) tall ok cells locals
    (List.all_eq_true.mpr fun n hn => (tab n hn).1),?_⟩
  refine certify (s:=s) (t:=m) (high:=b) rs ts ns k ys (by omega) tall ok cells ?_
    (List.all_eq_true.mpr fun n hn => (tab n hn).2)
  exact List.all_eq_true.mpr fun i hi => List.all_eq_true.mp locals i
    (List.mem_range.mpr (by have := List.mem_range.mp hi; omega))

end JSP233.GradeTrio
