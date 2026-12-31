module

public import Erdos272.Graded.N310.GradeQuadCert
import all Erdos272.Graded.N400.GradeWeight

@[expose] public section
namespace JSP233.GradeQuad
open StarCompletion GradeWindow GradeMass GradeBlock
open FirstSparseCut20258 PrivatePairExistence Density41 SparseSmall39
open GradeGaps (Rates cells)
open PrefixCharge (safe)
open RowWindow (Row)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000

open GradeTern (Caps base height)
open PrefixCharge (rate)

def short (m n : ℕ) : List Caps :=
  [⟨GradeFour.base n m (m-1),base n m (m-1),m+smallLayer m n,m⟩]

def full (m n : ℕ) : List Caps :=
  [⟨GradeFour.height n m m,height n m m,smallLayer m n,0⟩,
   ⟨GradeFour.base n m m,base n m m,m*m,0⟩]

structure Later (a b m : ℕ) : Prop where
  penult : Band a b m (m-1) (m+1) (short m) m
  last : Band a b m m (m+1) (full m) m

def next (levels : List ℕ) (u3 u4 E s m k h : ℕ) (ρ : Rates) (rs ts : List Row) (ys : List ℕ) (n : ℕ) :=
  test levels u3 u4 E s m m (m-1) (m+1) k h ρ (short m) rs ts ys n &&
  test levels u3 u4 E s m m m (m+1) k h ρ (full m) rs ts ys n

theorem lift {levels : List ℕ} {u3 u4 E s a b m k h : ℕ} {ρ : Rates} (rs ts : List Row) (ys ns : List ℕ)
    (bounds : 290≤a ∧ b≤317 ∧ 7≤m ∧ 7≤k ∧ k≤m+1 ∧ (b+1)/2≤h ∧ s+2≤a)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true ∧ rate rs=0 ∧ rate ts=0)
    (locals : GradeGaps.short E ρ (.pin 225 3 u3 :: .pin 225 4 u4 :: rs) ts k (m+1) h (m-1-1) ys=true)
    (cells : cells E ((.pin 225 3 u3 :: .pin 225 4 u4 :: rs)++ts) (m+1) h ρ 2 ns=true)
    (tab : (List.range' a (b+1-a)).all (next levels u3 u4 E s m k h ρ rs ts ys)=true) :
    Later a b m := by
  simp only [List.all_eq_true,next,Bool.and_eq_true] at tab
  refine ⟨certify (levels:=levels) (u3:=u3) (u4:=u4) (s:=s) (t:=m-1) (high:=b) rs ts ns k ys (by omega) tall ok cells locals
    (List.all_eq_true.mpr fun n hn => (tab n hn).1),?_⟩
  refine certify (levels:=levels) (u3:=u3) (u4:=u4) (s:=s) (t:=m) (high:=b) rs ts ns k ys (by omega) tall ok cells ?_
    (List.all_eq_true.mpr fun n hn => (tab n hn).2)
  exact List.all_eq_true.mpr fun i hi => List.all_eq_true.mp locals i
    (List.mem_range.mpr (by have := List.mem_range.mp hi; omega))

end JSP233.GradeQuad
