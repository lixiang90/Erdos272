module

public import Erdos272.Graded.N339.GradeCentreProbe

@[expose] public section
namespace JSP233.GradeCentre
open GradeGaps (Rates short cells)
open GradeTier (Early Middle Adjacent Later front origin frontCap origin_bound full)
open PrefixCharge (safe)
open RowWindow (Row)
set_option autoImplicit false
set_option maxHeartbeats 1700000

/-- Reuse every local inequality for both the short and the
penultimate population. -/
def both (E s m j u k h : ℕ) (ρ : Rates) (rs ts : List Row) (ys bs : List ℕ) (n : ℕ) :=
  probe E s m (origin m) (max (origin m) j) u k h ρ (frontCap m) rs ts ys bs n &&
  test E s m (m-1) (m-1) m k h ρ (front m) rs ts ys n

theorem step {E s a b m j k h : ℕ} {ρ : Rates} (rs ts : List Row) (ys bs ns : List ℕ)
    (bounds : 290≤a ∧ b≤399 ∧ 4≤j ∧ 7≤m ∧ 7≤k ∧ k≤m ∧ (b+1)/2≤h ∧ s+2≤a)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (locals : short E ρ rs ts k m h 2 ys=true)
    (cells : cells E (rs++ts) m h ρ 2 ns=true)
    (tab : (List.range' a (b+1-a)).all (both E s m j m k h ρ rs ts ys bs)=true) :
    Early a b m j m ∧ Middle a b m := by
  simp only [List.all_eq_true,both,Bool.and_eq_true] at tab
  have := origin_bound (show 7≤m by omega)
  refine ⟨stop (s:=s) (k:=k) rs ts ys bs ns (by omega) tall ok locals cells
    (List.all_eq_true.mpr fun n hn => (tab n hn).1),?_⟩
  refine certify (s:=s) (t:=m-1) (high:=b) rs ts ns k ys (by omega) tall ok cells ?_
    (List.all_eq_true.mpr fun n hn => (tab n hn).2)
  exact List.all_eq_true.mpr fun i hi => List.all_eq_true.mp locals i
    (List.mem_range.mpr (by have := List.mem_range.mp hi; omega))

def next (E s m k h : ℕ) (ρ : Rates) (rs ts : List Row) (ys : List ℕ) (n : ℕ) :=
  test E s m m (m-1) (m+1) k h ρ (GradeTier.short m) rs ts ys n &&
  test E s m m m (m+1) k h ρ (full m) rs ts ys n

theorem lift {E s a b m k h : ℕ} {ρ : Rates} (rs ts : List Row) (ys ns : List ℕ)
    (bounds : 290≤a ∧ b≤399 ∧ 7≤m ∧ 7≤k ∧ k≤m+1 ∧ (b+1)/2≤h ∧ s+2≤a)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (locals : short E ρ rs ts k (m+1) h (m-1-1) ys=true)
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

def joint (E s p j k h : ℕ) (ρ : Rates) (rs ts : List Row) (ys bs : List ℕ) (n : ℕ) :=
  both E s (p+1) j (p+1) k h ρ rs ts ys bs n &&
  next E s p k h ρ rs ts ys n

theorem adjacent {E s a b p j k h : ℕ} {ρ : Rates} (rs ts : List Row) (ys bs ns : List ℕ)
    (bounds : 290≤a ∧ b≤399 ∧ 4≤j ∧ 8≤p ∧ 7≤k ∧ k≤p+1 ∧ (b+1)/2≤h ∧ s+2≤a)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (locals : short E ρ rs ts k (p+1) h 2 ys=true)
    (cells : cells E (rs++ts) (p+1) h ρ 2 ns=true)
    (tab : (List.range' a (b+1-a)).all (joint E s p j k h ρ rs ts ys bs)=true) :
    Adjacent a b p j := by
  simp only [List.all_eq_true,joint,Bool.and_eq_true] at tab
  have pair : Early a b (p+1) j (p+1) ∧ Middle a b (p+1) :=
    step (s:=s) (k:=k) rs ts ys bs ns (by omega) tall ok locals cells
      (List.all_eq_true.mpr fun n hn => (tab n hn).1)
  refine ⟨pair.1,pair.2,lift (s:=s) (k:=k) rs ts ys ns (by omega) tall ok ?_ cells
    (List.all_eq_true.mpr fun n hn => (tab n hn).2)⟩
  exact List.all_eq_true.mpr fun i hi => List.all_eq_true.mp locals i
    (List.mem_range.mpr (by have := List.mem_range.mp hi; omega))

end JSP233.GradeCentre
