module

public import Erdos272.Certificates.N712.GapCoreBands
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace JSP233.GradeIncidence
open StarCompletion PrivatePairExistence FirstSparseCut20258
open scoped Classical BigOperators
set_option autoImplicit false

/-- Residues of the total weight and of the weight at each point recover
the weight of any given block. This works over a composite modulus too. -/
theorem residue_bound {Ω : Finset ℤ} {A : Finset (Finset ℤ)} {d : ℕ}
    (base : 1 < d) (inside : ∀ S ∈ A, S ⊆ Ω)
    (gram : ∀ S ∈ A, ∀ T ∈ A,
      ((S ∩ T).card : ZMod d) = 1 + if S = T then 1 else 0) :
    A.card ≤ Ω.card + 1 := by
  classical
  let _ : NeZero d := ⟨by omega⟩
  let mass (w : ↥A → ZMod d) (x : ℤ) := ∑ T : ↥A, if x ∈ T.val then w T else 0
  let code (w : ↥A → ZMod d) : ZMod d × (↥Ω → ZMod d) :=
    (∑ T, w T, fun x => mass w x.val)
  have recover (w : ↥A → ZMod d) (S : ↥A) :
      ∑ x ∈ S.val, mass w x = (∑ T, w T) + w S := by
    unfold mass
    rw [Finset.sum_comm]
    have entry (T : ↥A) :
        (∑ x ∈ S.val, if x ∈ T.val then w T else 0) =
          w T + if S = T then w T else 0 := by
      rw [← Finset.sum_filter, show S.val.filter (· ∈ T.val) = S.val ∩ T.val by ext; simp,
        Finset.sum_const, nsmul_eq_mul, gram _ S.property _ T.property]
      by_cases h : S = T
      · subst T; simp [add_mul]
      · have ne : S.val ≠ T.val := fun e => h (Subtype.ext e)
        simp [h, ne]
    simp_rw [entry, Finset.sum_add_distrib]
    simp
  have inj : Function.Injective code := by
    intro w v eq
    have total : ∑ T, w T = ∑ T, v T := congrArg Prod.fst eq
    funext S
    have same : ∑ x ∈ S.val, mass w x = ∑ x ∈ S.val, mass v x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      exact congrFun (congrArg Prod.snd eq) ⟨x, inside _ S.property hx⟩
    rw [recover, recover, total] at same
    exact add_left_cancel same
  have size := Fintype.card_le_of_injective code inj
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fun, ZMod.card,
    Fintype.card_coe, Fintype.card_coe, mul_comm, ← pow_succ] at size
  exact (Nat.pow_le_pow_iff_right base).mp size

/-- At a fixed size, absent an intermediate intersection, all off-diagonal
entries are 1 modulo m - 2, while each diagonal entry is 2. -/
theorem layer {N m : ℕ} {F A : Finset (Finset ℤ)}
    (lo : 4 ≤ m) (law : Legal (Ground N) F) (sub : A ⊆ F)
    (sizes : ∀ S ∈ A, S.card = m)
    (avoid : ¬∃ S ∈ A, ∃ T ∈ A, 2 ≤ (S ∩ T).card ∧ (S ∩ T).card ≤ m-2) :
    A.card ≤ N + 1 := by
  rw [← ground_card N]
  apply residue_bound (d:=m-2) (by omega) (fun S hs => law.1 S (sub hs))
  intro S hs T ht
  have sz := sizes S hs
  have eq : ((m-2 : ℕ) : ZMod (m-2)) = 0 := ZMod.natCast_self _
  by_cases same : S = T
  · subst T
    rw [Finset.inter_self, sz, ite_eq_left rfl]
    have t := congrArg (Nat.cast : ℕ → ZMod (m-2)) (show m = (m-2) + 1 + 1 by omega)
    simpa only [Nat.cast_add, Nat.cast_one, eq, zero_add] using t
  rw [ite_eq_right same, add_zero]
  have pos := Finset.card_pos.mpr (isAP_nonempty (law.2 S (sub hs) T (sub ht) same))
  have lt : (S ∩ T).card < m := by
    by_contra! ge
    have u := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : S ∩ T ⊆ S) (sz.le.trans ge)
    have v := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : S ∩ T ⊆ T) ((sizes T ht).le.trans ge)
    exact same (u.symm.trans v)
  by_cases two : 2 ≤ (S ∩ T).card
  · have large : ¬(S ∩ T).card ≤ m-2 := fun h => avoid ⟨S,hs,T,ht,two,h⟩
    rw [show (S ∩ T).card = (m-2) + 1 by omega, Nat.cast_add, Nat.cast_one, eq, zero_add]
  rw [show (S ∩ T).card = 1 by omega, Nat.cast_one]

/-- The exceptional alternative in the two-layer argument costs N + 1
at size m and at most N below it. -/
theorem combine {M : FlankPanel.Estimate} {m K a b : ℕ} (lo : 5 ≤ K) (km : K < m)
    (high : b ≤ M.ceiling) (normal : GapCoreWindow.Slice M m m K a b)
    (rare : ∀ {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ},
      a ≤ N → N ≤ b → Legal (Ground N) F → Cut N F m c T →
      GapCoreWindow.Mode M N m (m+1) m (m-1) F c →
      ((CrookedMembers F).filter (fun S => S.card<m+1)).card ≤ 2*N+1 →
      F.card ≤ B N) : FiniteCuts19227.Band m m a b := by
  classical
  intro i il ir N F c T left right law cut
  have eq : i=m := by omega
  subst i
  have hi := right.trans high
  rcases FlankPanel.threshold M law cut hi lo km with ⟨v,kv,vm,cr,first,cap⟩|⟨few,last⟩
  · exact normal left right law cut (v:=v)
      ⟨kv,vm,le_rfl,cr,first,fun _ => cap,fun h => (h rfl).elim⟩
  let A := (CrookedMembers F).filter fun S => S.card=m
  have sub : A ⊆ F := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have sz (S) (hs : S ∈ A) : S.card=m := (Finset.mem_filter.mp hs).2
  by_cases mid : ∃ S ∈ A, ∃ U ∈ A, 2 ≤ (S ∩ U).card ∧ (S ∩ U).card ≤ m-2
  · obtain ⟨S,hs,U,hu,l,u⟩ := mid
    apply normal left right law cut (v:=m)
    exact ⟨km.le,le_rfl,le_rfl,fun h => (lt_irrefl m h).elim,fun _ => few,
      fun _ => FlankPanel.unrooted M law cut hi (by omega) (sub hs) (sub hu)
        (sz S hs).le (sz U hu).le l u,fun h => (h rfl).elim⟩
  have small := layer (by omega) law sub sz mid
  have part : (CrookedMembers F).filter (fun S => S.card<m+1) ⊆
      (CrookedMembers F).filter (fun S => S.card<m) ∪ A := by
    intro S hs
    obtain ⟨mem,h⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_union.mpr ((lt_or_eq_of_le (Nat.le_of_lt_succ h)).imp
      (fun x => Finset.mem_filter.mpr ⟨mem,x⟩) (fun x => Finset.mem_filter.mpr ⟨mem,x⟩))
  have h := (Finset.card_le_card part).trans (Finset.card_union_le _ _)
  change A.card ≤ m*N at last
  apply rare left right law cut
  · refine ⟨by omega,le_rfl,by omega,fun h => (lt_irrefl m h).elim,fun _ => few,
      by omega,fun _ => ⟨rfl,?_⟩⟩
    rw [Nat.add_mul,one_mul]
    omega
  omega

end JSP233.GradeIncidence
