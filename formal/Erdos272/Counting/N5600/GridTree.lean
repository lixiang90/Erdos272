module

public import Erdos272.Counting.N5600.GridSpacing

@[expose] public section
namespace JSP233.GridWindow
open StarCompletion WeightWindow
open scoped Classical BigOperators
set_option autoImplicit false

private theorem cover_sum (f : ℕ → ℕ) {s : Finset ℕ} {xs : List ℕ}
    (cover : ∀ q∈s, q∈xs) : ∑ q∈s,f q ≤ (xs.map f).sum := by
  induction xs generalizing s with
  | nil =>
    have e : s=∅ := Finset.eq_empty_of_forall_notMem (fun q h => by simpa using cover q h)
    simp [e]
  | cons x xs ih =>
    have sub : ∀ q∈s.erase x, q∈xs := fun q h =>
      (List.mem_cons.mp (cover q (Finset.mem_of_mem_erase h))).resolve_left (Finset.mem_erase.mp h).1
    simp only [List.map_cons,List.sum_cons]
    have paid := ih sub
    by_cases mem : x∈s
    · rw [←Finset.add_sum_erase _ _ mem]
      exact Nat.add_le_add_left paid _
    · rw [Finset.erase_eq_of_notMem mem] at paid
      omega

/-- The common period g divides the true separation. The list kept contains
accepted denominators and todo still covers every unresolved divisor.
A failed test q removes its multiples. A successful test removes all m
whose joint period with lcm(q,g) is too large to occur. -/
def check (a K : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, g, todo, kept =>
    if ((todo ++ kept).map (limit a g)).sum ≤ K then true else
    match todo with
    | [] => false
    | q::qs =>
      let h := Nat.lcm q g
      (decide (q∣g) || check a K fuel g (qs.filter fun m => ¬q∣m) kept) &&
      (decide (5999<h) || check a K fuel h (qs.filter fun m => Nat.lcm m h≤5999) (q::kept))

def certify (a K : ℕ) := check a K a 1 (List.range' 2 (a-2)) [1]

private theorem sound {x y : ℤ} {N g a K fuel : ℕ} {todo kept : List ℕ}
    (xy : x<y) (gap : (y-x).toNat<N) (cap : N≤6000)
    (pos : 0<g) (div : g∣(y-x).toNat)
    (cover : ∀ q∈Finset.Ico 1 a, q∣(y-x).toNat → q∈todo++kept)
    (ok : check a K fuel g todo kept=true) :
    (Ground N ∩ region x y a).card ≤ K := by
  have dp : 0<(y-x).toNat := by omega
  induction fuel generalizing g todo kept with
  | zero => simp [check] at ok
  | succ fuel ih =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · next h =>
      refine (bounded_region xy pos (Nat.le_of_dvd dp div) cap).trans ((cover_sum _ ?_).trans h)
      intro m hm
      exact cover m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
    cases todo with
    | nil => simp at ok
    | cons q qs =>
      simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
      by_cases hit : q∣(y-x).toNat
      · have hd := Nat.lcm_dvd hit div
        have hp := Nat.pos_of_dvd_of_pos hd dp
        refine ih hp hd ?_ (ok.2.resolve_left (by have := Nat.le_of_dvd dp hd; omega))
        intro m hm dm
        have pair := Nat.le_of_dvd dp (Nat.lcm_dvd dm hd)
        have low : Nat.lcm m (Nat.lcm q g)≤5999 := by omega
        have mem := cover m hm dm
        simp only [List.mem_append,List.mem_cons,List.mem_filter,decide_eq_true_eq] at mem ⊢
        tauto
      · refine ih pos div ?_ (ok.1.resolve_left (fun d => hit (dvd_trans d div)))
        intro m hm dm
        have free : ¬q∣m := fun h => hit (dvd_trans h dm)
        have ne : m≠q := by rintro rfl; exact hit dm
        have mem := cover m hm dm
        simp only [List.mem_append,List.mem_cons,List.mem_filter,decide_eq_true_eq] at mem ⊢
        tauto

theorem certified {x y : ℤ} {N a K : ℕ} (xy : x<y) (gap : (y-x).toNat<N) (cap : N≤6000)
    (ok : certify a K=true) : (Ground N ∩ region x y a).card ≤ K := by
  apply sound xy gap cap (by decide : 0<1) (one_dvd _) _ ok
  intro q h _
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp h
  simp only [List.mem_append,List.mem_range'_1,List.mem_singleton]
  omega

#print axioms certified
end JSP233.GridWindow
