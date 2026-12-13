module

public import Erdos272.Certificates.N1095.CrossPrice
public import Erdos272.Counting.N1050.CrowdedThreshold

@[expose] public section
namespace JSP233.CrowdedWindow
open JointWindow (chargeAt)
open Width1360Window (fits)
set_option autoImplicit false

/-- The last two cases use different starting heights for row charges.
On the exceptional layer there is only one choice of v. -/
def rateIndex (m r v : ℕ) := if m=r then v-1 else v

def cap (m r t v : ℕ) (hit : Bool) :=
  if m=r then min (CrossWindow.cap m t v hit) (middle m v) else t*(m-1)+1

def count (m r t : ℕ) (hit : Bool) := if m=r then CrossWindow.count m t hit else r

def cost (ys : List ℕ) (b m r K h z t v P : ℕ) (hit : Bool) :=
  cap m r t v hit*P + b*chargeAt ys r K h (z+1) +
    (count m r t hit-1)*b*chargeAt ys r K h (max (z+1) v)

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
  | i, t::ts => decide (fits a b i h p (f+worst ys ps b m r K h i t)) &&
      steps ys ps a b m r K h p f t ts

theorem price {ys ts : List ℕ} {ps : List (ℕ × ℕ)} {a b m r K h p f P v s i : ℕ}
    (hit : Bool) (row : (v,P)∈ps) (small : i<s) (sr : s≤m)
    (ok : steps ys ps a b m r K h p f i ts=true) :
    ∃ z t, z<s ∧ s≤t ∧ fits a b z h p (f+cost ys b m r K h z t v P hit) := by
  induction ts generalizing i with
  | nil => simp only [steps, decide_eq_true_eq] at ok; omega
  | cons t ts ih =>
    simp only [steps, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases st : s≤t
    · refine ⟨i,t,small,st,?_⟩
      have lim : cost ys b m r K h i t v P hit≤worst ys ps b m r K h i t := by
        apply le_trans (b:=max (cost ys b m r K h i t v P true) (cost ys b m r K h i t v P false))
        · cases hit
          · exact le_max_right ..
          · exact le_max_left ..
        apply bounded
        exact List.mem_map.mpr ⟨(v,P),row,rfl⟩
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left 6000000 (Nat.add_le_add_left lim f)) _).trans ok.1
    exact ih (by omega) ok.2

#print axioms price
end JSP233.CrowdedWindow
