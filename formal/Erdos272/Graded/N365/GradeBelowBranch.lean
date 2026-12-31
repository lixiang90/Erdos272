module

public import Erdos272.Graded.N365.GradeBelowShadow

@[expose] public section
namespace JSP233.GradeBelow
open StarCompletion PrivatePairExistence IntrinsicTriples208 SparseSmall39 AnchorCompletion38
open FirstSparseCut20258 Density41 CenterFill GradeFresh
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {N s d u h m : ℕ} {c : ℤ} {F : Finset (Finset ℤ)} {T : Finset ℤ}

/-- The prefix here only concerns non-progressions. -/
def Shared (F : Finset (Finset ℤ)) (c : ℤ) (b : ℕ) : Prop :=
  ∀ S∈CrookedMembers F, S.card≤b → c∈S

/-- The weight at s pays for every crooked omitter. In particular the
conclusion also excludes progressions missing c. -/
theorem raise (lo : 62≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (bad : B N<F.card) (ok : Paid N s d u h)
    (small : ∀ S∈F,S.card≤d → c∈S)
    (long : ∀ S∈crooked F c, s≤S.card) (mem : T∈F) (out : c∉T) : u<T.card := by
  by_contra! short
  obtain ⟨a,b,hp,rate,fit⟩ := ok
  have cost (S) (hs : S∈crooked F c) : h≤(Pool S).card :=
    UniformCardPool20258.pool_floor (by omega : N≤2^18)
      (law.1 S (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1)
      (Finset.mem_filter.mp hs).2 a b (long S hs) rate
  have need := budget lo hi law bad hp small mem out cost
  have d1 := Nat.mul_le_mul_left (h-1) (degreeBudget_mono N short)
  have d2 := Nat.mul_le_mul_left h (Nat.mul_le_mul_right (∑ i∈Finset.range (d+1),i.choose 2) short)
  unfold fits at fit
  rw [B,Nat.choose_two_right] at need
  simp only [Nat.mul_add,Nat.mul_assoc] at fit need
  omega

/-- Even a short AP avoiding c forces a short non-AP avoiding c. -/
theorem small_root (lo : 290≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) (root : Shared F c (topSize N)) :
    ∀ S∈F, S.card≤8 → c∈S := by
  intro V v sz
  by_contra out
  have many := replaceShort (by omega) hi law bad v out sz
  obtain ⟨S,hs⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt many)
  obtain ⟨cr,len⟩ := Finset.mem_filter.mp hs
  obtain ⟨a,no⟩ := Finset.mem_filter.mp cr
  obtain ⟨mem,miss⟩ := Finset.mem_filter.mp a
  apply miss (root S (Finset.mem_filter.mpr ⟨mem,no⟩) _)
  unfold stopAt at len
  unfold topSize
  split_ifs at * <;> omega

theorem minimum (lo : 290≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) (root : Shared F c (topSize N)) :
    ∀ S∈Avoiders F c, lower N≤S.card := by
  have small := small_root lo hi law bad root
  have long (S) (hs : S∈crooked F c) : topSize N+1≤S.card := by
    obtain ⟨a,no⟩ := Finset.mem_filter.mp hs
    obtain ⟨mem,miss⟩ := Finset.mem_filter.mp a
    exact Nat.lt_of_not_ge fun len => miss (root S (Finset.mem_filter.mpr ⟨mem,no⟩) len)
  intro S hs
  obtain ⟨mem,out⟩ := Finset.mem_filter.mp hs
  have := raise (by omega) (by omega) law bad (paid lo hi)
    (fun V v sz => small V v (by unfold depth at sz; split at sz <;> omega)) long mem out
  omega

def start (n : ℕ) := if n<310 then 6 else if n<370 then 8 else 9

/-- A first cut without any restriction of the form 12*m ≤ N. -/
structure First (N : ℕ) (F : Finset (Finset ℤ)) (m : ℕ) (c : ℤ) (T : Finset ℤ) : Prop where
  ground : c∈Ground N
  omitter : T∈CrookedMembers F
  misses : c∉T
  size : T.card=m
  all_miss : ∀ x∈Ground N,∃ Q∈CrookedMembers F,x∉Q ∧ Q.card≤m
  earlier : ∀ S∈CrookedMembers F,c∉S → m≤S.card

theorem First.sparse (cut : First N F m c T) (room : 12*m≤N) : Cut N F m c T := by
  have lift (Q) (hq : Q∈CrookedMembers F) (sm : Q.card≤m) : Q∈SparseCrooked N 12 F :=
    actual_sparse_membership.mpr ⟨(Finset.mem_filter.mp hq).1,(Finset.mem_filter.mp hq).2,
      (Nat.mul_le_mul_left _ sm).trans room⟩
  refine ⟨cut.ground,lift T cut.omitter cut.size.le,cut.misses,cut.size,?_,?_⟩
  · intro x gx
    obtain ⟨Q,hq,out,sm⟩ := cut.all_miss x gx
    exact ⟨Q,lift Q hq sm,out,sm⟩
  · intro S mem miss
    obtain ⟨a,b,_⟩ := actual_sparse_membership.mp mem
    exact cut.earlier S (Finset.mem_filter.mpr ⟨a,b⟩) miss

/-- The two alternatives used by the finite-range proof. The initial
nonempty intersection gives the lower endpoint of the cut interval. -/
theorem alternatives (lo : 290≤N) (hi : N≤399) (law : Legal (Ground N) F) (bad : B N<F.card) :
    (∃ c∈Ground N, Shared F c (topSize N) ∧
      (∀ S∈Avoiders F c, lower N≤S.card) ∧
      ∃ S∈Avoiders F c, 100*S.card<58*N) ∨
    ∃ m c T, start N≤m ∧ m≤topSize N ∧ First N F m c T := by
  by_cases common : ∃ c∈Ground N, Shared F c (topSize N)
  · obtain ⟨x,hx,root⟩ := common
    exact .inl ⟨x,hx,root,minimum lo hi law bad root,GradeDense.short58 (by omega) hi hx law bad⟩
  right
  have early : ∃ x∈Ground N, Shared F x (start N-1) := by
    by_cases low : N<310
    · obtain ⟨x,hx,h⟩ := GradeFresh.common (by omega) hi law bad
      exact ⟨x,hx,fun S hs len => h S (Finset.mem_filter.mp hs).1 (by
        unfold start at len; unfold initial; split_ifs at * <;> omega)⟩
    obtain ⟨x,hx,h⟩ := sharedPrefix (by omega) hi law bad
    exact ⟨x,hx,fun S hs len => h S hs (by
      unfold start at len; unfold GradeFresh.reach; split_ifs at * <;> omega)⟩
  let clear (i : ℕ) := ∀ x∈Ground N, ∃ Q∈CrookedMembers F, x∉Q ∧ Q.card ≤ i
  have last : clear (topSize N) := by
    intro x hx
    by_contra! no
    exact common ⟨x,hx,fun Q hq sz => Classical.byContradiction fun miss => sz.not_gt (no Q hq miss)⟩
  have ex : ∃ i, clear i := ⟨_,last⟩
  let i := Nat.find ex
  have all_miss : clear i := Nat.find_spec ex
  have first : start N ≤ i := by
    obtain ⟨x,hx,h⟩ := early
    obtain ⟨Q,hq,out,sz⟩ := all_miss x hx
    exact le_of_not_gt fun lt => out (h Q hq (by omega))
  have prev : ∃ x∈Ground N, ∀ Q∈CrookedMembers F,x∉Q → i≤Q.card := by
    by_contra! no
    apply Nat.find_min ex (show i-1 < i by unfold start at first; split_ifs at first <;> omega)
    intro x hx
    obtain ⟨Q,hq,out,sz⟩ := no x hx
    exact ⟨Q,hq,out,by omega⟩
  obtain ⟨x,gx,h⟩ := prev
  obtain ⟨Q,hq,out,len⟩ := all_miss x gx
  exact ⟨i,x,Q,first,Nat.find_min' ex last,gx,hq,out,len.antisymm (h Q hq out),all_miss,h⟩

end JSP233.GradeBelow
