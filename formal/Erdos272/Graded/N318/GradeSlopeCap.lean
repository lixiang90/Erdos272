module

public import Erdos272.Graded.N318.GradeSlopeStart

@[expose] public section
namespace JSP233.GradeSlope
open StarCompletion GradeBelow APGeometry APCount41 GradeEscape
open GradeRange (chunk)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {N c L R m : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ} {x : ℤ}

open GradeRing (rate enough shortfall)
open GradeOrbit (remote)
open PrivatePairExistence

def flat (n : ℕ) := 83*n/10

private theorem fixed {l : ℕ} (ll : 26≤l) (lh : l≤35) :
    rate l 9 (remote (l-1) 9) := by
  interval_cases l <;> decide +kernel

private def paid (n l : ℕ) :=
  enough n l 9 (3*n/4) (remote (l-1) 9) l 4 l (flat n)

private theorem tests {l : ℕ} (lo : 290≤N) (hi : N≤338) (ll : 26≤l) (lh : l≤35) :
    paid N l=true := by
  have ok : (List.range' 290 49).all (fun n => (List.range' 26 10).all (paid n))=true := by
    iterate 24 (apply chunk 2; · as_aux_lemma => decide +kernel)
    decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp ok N
    (List.mem_range'_1.mpr ⟨lo,by omega⟩)) l (List.mem_range'_1.mpr ⟨ll,by omega⟩)

/-- A uniform linear estimate, even when the first crooked avoider
has only 26 members. Above 35 use the quadratic tail. -/
theorem few (lo : 290≤N) (hi : N≤338) (hx : x∈Ground N) (law : Legal (Ground N) F)
    (bad : B N<F.card) (root : Shared F x (topSize N)) : (omitted F x).card<flat N := by
  rcases (omitted F x).eq_empty_or_nonempty with empty|ne
  · rw [empty,Finset.card_empty]
    unfold flat
    omega
  obtain ⟨T,ht,least⟩ := Finset.exists_min_image _ Finset.card ne
  by_cases large : 36≤T.card
  · have bound := (count lo (by omega) hx law bad root).2 (fun S hs => large.trans (least S hs))
    unfold flat
    unfold tailCap at bound
    split_ifs at bound <;> omega
  obtain ⟨cr,out⟩ := Finset.mem_filter.mp ht
  have mem := (Finset.mem_filter.mp cr).1
  have long := initial lo hi law bad root T mem out
  have len : 26≤T.card := by unfold base at long;omega
  have small (U) (hu : U∈F) (sm : U.card≤4) : x∈U :=
    small_root lo (by omega) law bad root U hu (by omega)
  exact shortfall lo (by omega) law bad small mem out le_rfl mem out le_rfl
    (by omega) (by omega) least (fixed len (by omega)) (tests lo hi len (by omega))

end JSP233.GradeSlope
