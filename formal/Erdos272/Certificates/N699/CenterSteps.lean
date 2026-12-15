module

public import Erdos272.Certificates.N699.CenterGrid
public import Erdos272.Certificates.N704.OutsidePrice

@[expose] public section
namespace JSP233.CenterBands
open JointWindow (chargeAt)
open CenterFill (fits)
open OutsideBands (debit)
open SparseSmall39 (DegreeBudget)
open CrowdedWindow (count middle)
open PrefixCharge (Five)
open FirstSparseCut20258 StarCompletion

set_option autoImplicit false

/-- Deduct the earlier hits inside the degree budget before removing
the first block of b members at the higher short-size price. -/
def remainder (b m r t : ℕ) (hit : Bool) :=
  (if m=r then DegreeBudget b (count m r t hit) else r*b) - b

theorem premium {b W h X E D : ℕ} (all : E≤b+W) (first : D≤b ∨ X=h) :
    E*min h X+D*(h-min h X) ≤ b*h+W*X := by
  have a := Nat.mul_le_mul_right (min h X) all
  have c : D*(h-min h X)≤b*(h-min h X) := by
    rcases first with u|rfl
    · exact Nat.mul_le_mul_right _ u
    simp
  have d := Nat.mul_le_mul_left W (min_le_right h X)
  rw [Nat.add_mul] at a
  rw [Nat.mul_sub b] at c
  have := Nat.mul_le_mul_left b (min_le_left h X)
  omega

def cost (ys : List ℕ) (b m r K h z t v P : ℕ) (hit : Bool) :=
  debit b m r t v hit*P + b*chargeAt ys r K h (z+1) +
    remainder b m r t hit*chargeAt ys r K h (max (z+1) v)

def worst (ys : List ℕ) (ps : List (ℕ × ℕ)) (b m r K h z t : ℕ) :=
  (ps.map fun u => max (cost ys b m r K h z t u.1 u.2 true)
    (cost ys b m r K h z t u.1 u.2 false)).foldr max 0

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
def steps (ys : List ℕ) (ps : List (ℕ × ℕ)) (a b m r K h p f : ℕ) : ℕ → List ℕ → Bool
  | i, [] => decide (m ≤ i)
  | i, t::ts => decide (t≤m ∧ fits a b i h p (f+worst ys ps b m r K h i t)) &&
      steps ys ps a b m r K h p f t ts

theorem price {ys ts : List ℕ} {ps : List (ℕ × ℕ)} {a b m r K h p f P v s i : ℕ}
    (hit : Bool) (row : (v,P)∈ps) (small : i<s) (sr : s≤m)
    (ok : steps ys ps a b m r K h p f i ts=true) :
    ∃ z t, z<s ∧ s≤t ∧ t≤m ∧ fits a b z h p (f+cost ys b m r K h z t v P hit) := by
  induction ts generalizing i with
  | nil => simp only [steps, decide_eq_true_eq] at ok; omega
  | cons t ts ih =>
    simp only [steps, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases st : s≤t
    · refine ⟨i,t,small,st,ok.1.1,?_⟩
      have lim : cost ys b m r K h i t v P hit≤worst ys ps b m r K h i t := by
        apply le_trans (b:=max (cost ys b m r K h i t v P true) (cost ys b m r K h i t v P false))
        · cases hit
          · exact le_max_right ..
          · exact le_max_left ..
        apply bounded
        exact List.mem_map.mpr ⟨(v,P),row,rfl⟩
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left 6000000 (Nat.add_le_add_left lim f)) _).trans ok.1.2
    exact ih (by omega) ok.2

#print axioms price
end JSP233.CenterBands
