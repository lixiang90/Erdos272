module

public import Erdos272.Certificates.N1120.JointLocal

@[expose] public section
namespace JSP233.CrossWindow
open JointWindow (chargeAt)
open Width1360Window (fits)
set_option autoImplicit false

/-- If a shortest member contains the root, removing the root reduces
the rectangular transversal by a point whenever the crossing is available.
Otherwise this member itself bounds the degree of the root. -/
def cap (r t v : ℕ) (hit : Bool) :=
  min (t*(r-1)+1) (r+min (v-1) (if hit=true ∧ v<r then t-1 else t)*(v-1))

def count (r t : ℕ) (hit : Bool) := if hit then r else t

def cost (ys : List ℕ) (b r K h z t v P : ℕ) (hit : Bool) :=
  cap r t v hit*P + b*chargeAt ys r K h (z+1) +
    (count r t hit-1)*b*chargeAt ys r K h (max (z+1) v)

def worst (ys : List ℕ) (ps : List (ℕ × ℕ)) (b r K h z t : ℕ) :=
  (ps.map fun u => max (cost ys b r K h z t u.1 u.2 true)
    (cost ys b r K h z t u.1 u.2 false)).foldr max 0

private theorem bounded {L : List ℕ} {n : ℕ} (mem : n∈L) : n≤L.foldr max 0 := by
  induction L with
  | nil => simp at mem
  | cons head tail ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl|m
    · exact le_max_left ..
    · exact (ih m).trans (le_max_right ..)

/-- The two endpoints bound the number of hits and the earliest size
at which the remaining short members can incur a charge. -/
def steps (ys : List ℕ) (ps : List (ℕ × ℕ)) (a b r K h p f : ℕ) : ℕ → List ℕ → Bool
  | i, [] => decide (r ≤ i)
  | i, t::ts => decide (fits a b i h p (f+worst ys ps b r K h i t)) &&
      steps ys ps a b r K h p f t ts

theorem price {ys ts : List ℕ} {ps : List (ℕ × ℕ)} {a b r K h p f P v s i : ℕ}
    (hit : Bool) (row : (v,P)∈ps) (small : i<s) (sr : s≤r)
    (ok : steps ys ps a b r K h p f i ts=true) :
    ∃ z t, z<s ∧ s≤t ∧ fits a b z h p (f+cost ys b r K h z t v P hit) := by
  induction ts generalizing i with
  | nil => simp only [steps, decide_eq_true_eq] at ok; omega
  | cons t ts ih =>
    simp only [steps, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases st : s≤t
    · refine ⟨i,t,small,st,?_⟩
      have lim : cost ys b r K h i t v P hit≤worst ys ps b r K h i t := by
        apply le_trans (b:=max (cost ys b r K h i t v P true) (cost ys b r K h i t v P false))
        · cases hit
          · exact le_max_right ..
          · exact le_max_left ..
        apply bounded
        exact List.mem_map.mpr ⟨(v,P),row,rfl⟩
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left 6000000 (Nat.add_le_add_left lim f)) _).trans ok.1
    exact ih (by omega) ok.2

#print axioms price
end JSP233.CrossWindow
