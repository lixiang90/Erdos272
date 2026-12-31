module

public import Erdos272.Graded.N318.GradeThirdCert
import all Erdos272.Graded.N400.GradeWeight

@[expose] public section
namespace JSP233.GradeTern
open StarCompletion GradeWindow GradeMass GradeBlock
open FirstSparseCut20258 PrivatePairExistence Density41 SparseSmall39
open GradeGaps (Rates cells)
open PrefixCharge (safe)
open RowWindow (Row)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000

/-- Parallel bounds for the two truncated defect sums. The middle row
covers every population up to the packing threshold. -/
def prices (m n : ℕ) : List Caps :=
  [⟨GradeArcs.ceiling n m,ceiling n m,m,0⟩,
   ⟨GradeTrio.height n m (m-1),height n m (m-1),GradePacking.threshold n m (m-1) 4,0⟩,
   ⟨GradeTrio.top n m (m-1),top n m (m-1),DegreeBudget n m,0⟩]

abbrev Terminal (a b m : ℕ) := Band a b (m-1) (m-1) m (prices m)

def short (m n : ℕ) : List Caps :=
  [⟨GradeTrio.base n m (m-1),base n m (m-1),m+smallLayer m n,m⟩]

def full (m n : ℕ) : List Caps :=
  [⟨GradeTrio.height n m m,height n m m,smallLayer m n,0⟩,
   ⟨GradeTrio.base n m m,base n m m,m*m,0⟩]

structure Later (a b m : ℕ) : Prop where
  penult : Band a b m (m-1) (m+1) (short m) m
  last : Band a b m m (m+1) (full m) m

theorem ofTrio {a b m : ℕ} (h : GradeTrio.Later a b m) : Later a b m := by
  constructor
  · intro N F c T lo hi law bad cut least x hx caps
    simp only [short,List.mem_singleton] at hx
    subst x
    exact h.penult lo hi law bad cut least _ List.mem_cons_self ⟨caps.1,caps.2.2⟩
  intro N F c T lo hi law bad cut least x hx caps
  simp [full] at hx
  rcases hx with rfl|rfl
  · exact h.last lo hi law bad cut least _ List.mem_cons_self ⟨caps.1,caps.2.2⟩
  exact h.last lo hi law bad cut least _ (List.mem_cons_of_mem _ List.mem_cons_self) ⟨caps.1,caps.2.2⟩

def next (u3 E s m k h : ℕ) (ρ : Rates) (rs ts : List Row) (ys : List ℕ) (n : ℕ) :=
  test u3 E s m m (m-1) (m+1) k h ρ (short m) rs ts ys n &&
  test u3 E s m m m (m+1) k h ρ (full m) rs ts ys n

theorem lift {u3 E s a b m k h : ℕ} {ρ : Rates} (rs ts : List Row) (ys ns : List ℕ)
    (bounds : 290≤a ∧ b≤399 ∧ 7≤m ∧ 7≤k ∧ k≤m+1 ∧ (b+1)/2≤h ∧ s+2≤a)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (locals : GradeGaps.short E ρ (.pin 225 3 u3 :: rs) ts k (m+1) h (m-1-1) ys=true)
    (cells : cells E ((.pin 225 3 u3 :: rs)++ts) (m+1) h ρ 2 ns=true)
    (tab : (List.range' a (b+1-a)).all (next u3 E s m k h ρ rs ts ys)=true) :
    Later a b m := by
  simp only [List.all_eq_true,next,Bool.and_eq_true] at tab
  refine ⟨certify (u3:=u3) (s:=s) (t:=m-1) (high:=b) rs ts ns k ys (by omega) tall ok cells locals
    (List.all_eq_true.mpr fun n hn => (tab n hn).1),?_⟩
  refine certify (u3:=u3) (s:=s) (t:=m) (high:=b) rs ts ns k ys (by omega) tall ok cells ?_
    (List.all_eq_true.mpr fun n hn => (tab n hn).2)
  exact List.all_eq_true.mpr fun i hi => List.all_eq_true.mp locals i
    (List.mem_range.mpr (by have := List.mem_range.mp hi; omega))

end JSP233.GradeTern
