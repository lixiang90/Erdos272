module

public import Erdos272.Graded.N318.GradeTrioShort
public import Erdos272.Graded.N318.GradeTrioDense
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeTrio
open StarCompletion GradeWindow GradeMass GradeBlock GradePacking GradeRelay
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39
open GradeBelow (cost pairCost denseCost)
open GradePivot (Caps)
open GradeOmit (Band)
open GradeArcs (combined)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {N m v p q a b : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {P Q T J K : Finset ℤ}

/-- The second split is largest at the singleton endpoint. Only the
size of the first intersection remains to be tested. -/
def height (n m s : ℕ) :=
  ((List.range' 2 (s-2)).map (fun j => base n m j+cost n (s-j) (s-j))).foldr max 0

theorem collapse (mn : 2*m≤N) (sm : v≤m) :
    denseCost N m v≤height N m v := by
  unfold denseCost
  apply Finset.sup_le
  intro j hj
  obtain ⟨jl,ju⟩ := Finset.mem_Ico.mp hj
  apply Finset.sup_le
  intro k hk
  have dom (x : ℕ) (L : List ℕ) (mem : x∈L) : x≤L.foldr max 0 := by
    induction L with
    | nil => simp at mem
    | cons a L ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp mem with e|mem
      · exact e.le.trans (le_max_left ..)
      exact (ih mem).trans (le_max_right ..)
  obtain ⟨kl,ku⟩ := Finset.mem_Ico.mp hk
  refine (Nat.add_le_add_right (endpoint mn (by omega : j≤m) kl ku) _).trans ?_
  exact dom _ _ (List.mem_map.mpr ⟨j,List.mem_range'_1.mpr ⟨jl,by omega⟩,rfl⟩)

theorem crowded (hi : N≤399) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (pos : 0<m) (mn : 2*m≤N) (many : m*m<(before F (m+1)).card) :
    mass F≤height N m m := by
  have ht := (actual_sparse_membership.mp cut.omitter).1
  refine le_trans (GradeBelow.crowded_mass hi law cut pos le_rfl (P:=T) ?_
    (by rwa [cut.size])) (collapse mn le_rfl)
  exact fun _ h => meets_of_mem law ht (Finset.card_pos.mp (by rwa [cut.size])) _
    (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1

theorem penultimate (hi : N≤399) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (pos : 0<m) (mn : 2*m≤N) (many : m<(before F m).card) :
    mass F≤height N m (m-1) := by
  have sparse := cut.sparse
  have root : meets (before F m) {c} := by
    intro S hs
    obtain ⟨inc,sm⟩ := Finset.mem_filter.mp hs
    obtain ⟨mem,bad⟩ := Finset.mem_filter.mp inc
    have yes : c∈S := by
      by_contra no
      exact sm.not_ge (cut.minimum _ (actual_sparse_membership.mpr ⟨mem,bad,by omega⟩) no)
    exact ⟨c,Finset.mem_inter.mpr ⟨yes,Finset.mem_singleton_self _⟩⟩
  have num : ({c}:Finset ℤ).card*m<(before F m).card := by simpa using many
  rw [←show m-1+1=m by omega] at root
  have h := GradeBelow.crowded_mass (s:=m-1) hi law cut pos (by omega) root (by rwa [Nat.sub_add_cancel pos])
  exact h.trans (collapse mn (by omega))

def short (m n : ℕ) : List Caps :=
  [⟨base n m (m-1),m+smallLayer m n,m⟩]

def full (m n : ℕ) : List Caps :=
  [⟨height n m m,smallLayer m n,0⟩,⟨base n m m,m*m,0⟩]

structure Later (a b m : ℕ) : Prop where
  penult : Band a b m (m-1) (m+1) (short m) m
  last : Band a b m m (m+1) (full m) m

end JSP233.GradeTrio
