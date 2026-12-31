module

public import Erdos272.Graded.N400.GradeTier

@[expose] public section
namespace JSP233.GradeTier
open GradeWindow FirstSparseCut20258 StarCompletion
open PrefixCharge (safe)
open RowWindow (Row)
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The same prices cover the front of cut p+1 and the last two
lengths at cut p. The allowed size of a secondary transversal is
still the actual cut, used separately on the two sides. -/
structure Adjacent (a b p j : ℕ) : Prop where
  early : Early a b (p+1) j (p+1)
  middle : Middle a b (p+1)
  previous : Later a b p

def joint (s p j k h ρ : ℕ) (rs ts : List Row) (ys bs : List ℕ) (n : ℕ) :=
  both s (p+1) j (p+1) k h ρ rs ts ys bs n &&
  GradeTier.next s p k h ρ rs ts ys n

theorem adjacent {s a b p j k h ρ : ℕ} (rs ts : List Row) (ys bs ns : List ℕ)
    (bounds : 290≤a ∧ b≤698 ∧ 4≤j ∧ 8≤p ∧ 9≤k ∧ k≤p+1 ∧ (b+1)/2≤h ∧ s+2≤a)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (locals : GradeCell.short rs ts k (p+1) h 2 ys=true)
    (cells : GradeCell.cells (rs++ts) (p+1) h ρ 2 ns=true)
    (tab : (List.range' a (b+1-a)).all (joint s p j k h ρ rs ts ys bs)=true) :
    Adjacent a b p j := by
  simp only [List.all_eq_true,joint,Bool.and_eq_true] at tab
  have pair : Early a b (p+1) j (p+1) ∧ Middle a b (p+1) :=
    step (s:=s) (k:=k) rs ts ys bs ns (by omega) tall ok locals cells
      (List.all_eq_true.mpr fun n hn => (tab n hn).1)
  refine ⟨pair.1,pair.2,lift (s:=s) (k:=k) rs ts ys ns (by omega) tall ok ?_ cells
    (List.all_eq_true.mpr fun n hn => (tab n hn).2)⟩
  exact List.all_eq_true.mpr fun i hi => List.all_eq_true.mp locals i
    (List.mem_range.mpr (by have := List.mem_range.mp hi; omega))

theorem Later.onBand {a b c d m : ℕ} (x : Later a b m) (l : a≤c) (u : d≤b) :
    Later c d m := by
  constructor
  · intro n F z T lo hi; exact x.penult (l.trans lo) (hi.trans u) (F:=F) (c:=z) (T:=T)
  · intro n F z T lo hi; exact x.last (l.trans lo) (hi.trans u) (F:=F) (c:=z) (T:=T)

theorem Later.join {a b c m : ℕ} (x : Later a b m) (y : Later (b+1) c m) :
    Later a c m := by
  constructor
  · intro n F z T lo hi
    by_cases l : n≤b
    · exact x.penult lo l (F:=F) (c:=z) (T:=T)
    exact y.penult (by omega) hi (F:=F) (c:=z) (T:=T)
  · intro n F z T lo hi
    by_cases l : n≤b
    · exact x.last lo l (F:=F) (c:=z) (T:=T)
    exact y.last (by omega) hi (F:=F) (c:=z) (T:=T)

/-- Restrict the uniform estimate to an earlier range for comparison. -/
theorem Adjacent.restrict {p : ℕ} (x : Adjacent 500 698 p 6) (b j u : ℕ)
    (bounds : b≤698 ∧ 6≤j) : Early 500 b (p+1) j u ∧ Middle 500 b (p+1) := by
  constructor
  · intro n F c T P v lo hi law bad cut hp len small least start _ vm frame
    exact x.early lo (by omega) law bad cut hp len small least (by omega) vm vm frame
  · intro n F z T lo hi
    exact x.middle lo (by omega) (F:=F) (c:=z) (T:=T)

end JSP233.GradeTier
