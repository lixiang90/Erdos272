module

public import Erdos272.Certificates.N1120.JointLocal

@[expose] public section
namespace JSP233.JointWindow
open Width1360Window (fits)
set_option autoImplicit false

/-- For a smallest nontrivial member of size ≤t take the best of the
ordinary, square and rectangular transversal estimates. -/
def cap (r t v : ℕ) := min (t*(r-1)+1) (r+min (v-1) t*(v-1))

def cost (ys : List ℕ) (r K h P W t v : ℕ) :=
  cap r t v*P+W*chargeAt ys r K h v

def worst (ys : List ℕ) (r K h P W t : ℕ) :=
  ((List.range (r-K+1)).map fun i => cost ys r K h P W t (K+i)).foldr max 0

private theorem bounded {L : List ℕ} {n : ℕ} (mem : n∈L) : n≤L.foldr max 0 := by
  induction L with
  | nil => simp at mem
  | cons head tail ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl|m
    · exact le_max_left ..
    · exact (ih m).trans (le_max_right ..)

/-- Only the upper endpoint of each size interval enters the transversal
price. The lower endpoint bounds the slots available to progressions. -/
def steps (ys : List ℕ) (a b r K h p f P W : ℕ) : ℕ → List ℕ → Bool
  | i, [] => decide (r ≤ i)
  | i, t::ts => decide (fits a b i h p (f+worst ys r K h P W t)) &&
      steps ys a b r K h p f P W t ts

theorem price {ys ts : List ℕ} {a b r K h p f P W v s i : ℕ} (kv : K≤v) (vr : v≤r)
    (small : i<s) (sr : s≤r) (ok : steps ys a b r K h p f P W i ts=true) :
    ∃ z t, z<s ∧ s≤t ∧ fits a b z h p (f+cost ys r K h P W t v) := by
  induction ts generalizing i with
  | nil => simp only [steps, decide_eq_true_eq] at ok; omega
  | cons t ts ih =>
    simp only [steps, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases st : s≤t
    · refine ⟨i,t,small,st,?_⟩
      have lim : cost ys r K h P W t v≤worst ys r K h P W t := by
        apply bounded
        exact List.mem_map.mpr ⟨v-K,List.mem_range.mpr (by omega),by rw [Nat.add_sub_of_le kv]⟩
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left 6000000 (Nat.add_le_add_left lim f)) _).trans ok.1
    exact ih (by omega) ok.2

#print axioms price
end JSP233.JointWindow
