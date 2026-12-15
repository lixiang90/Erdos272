module

public import Erdos272.Counting.N707.PrefixCost
public import Erdos272.Certificates.N707.PrefixCharge
public import Erdos272.Counting.N710.ShortTariff

@[expose] public section
namespace JSP233.PrefixBands
open JointWindow (chargeAt)
open Width1360Window (fits)
open CrowdedWindow (count middle)
open PrefixCharge (Five)
open FirstSparseCut20258 StarCompletion

set_option autoImplicit false

def debit (b m r t v : ℕ) (hit : Bool) :=
  let a := PrefixCost.ordinary b m t
  if m=r then
    let d := min a (middle m v*(b+FlankPanel.bonus ShortPanel.latest 5 (v-1)))
    if v<m then min d (PrefixCost.crossed b m v (if hit then t-1 else t)) else d
  else a

def cost (ys : List ℕ) (b m r K h z t v P : ℕ) (hit : Bool) :=
  debit b m r t v hit*P + b*chargeAt ys r K h (z+1) +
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
end JSP233.PrefixBands
