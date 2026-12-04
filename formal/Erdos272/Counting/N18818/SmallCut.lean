module

public import Erdos272.Counting.N18818.ShortLayer

@[expose] public section
namespace JSP233.ShortLayer
open StarCompletion PrivatePairExistence
open scoped Classical
noncomputable section
set_option autoImplicit false

private def linear (u : ℝ) := 13/2 - 41/40 - (1-488/16000)*u
private def slack (u n : ℝ) := (88749/1000000)*n^2+linear u*n+(1-488/16000)*u-7000

private theorem finish {N U : ℕ} {a : ℝ} {F : Finset (Finset ℤ)} (lo : 1201 ≤ N) (hi : N ≤ 19201)
    (legal : Legal (Ground N) F) (large : ∀ S ∈ F, 41 ≤ S.card)
    (cap : (CrookedMembers F).card ≤ U*(N-2)) (start : a ≤ (N : ℝ)-1)
    (atStart : 0 ≤ slack U a) (slope : 0 ≤ 2*(88749/1000000 : ℝ)*a+linear U) :
    F.card ≤ B N := by
  let n : ℝ := (N : ℝ)-1
  have paid : 0 ≤ slack U n := by
    unfold slack at atStart ⊢
    nlinarith only [atStart,mul_nonneg slope (sub_nonneg.mpr (show a≤n from start)),sq_nonneg (n-a)]
  have bound := count lo hi legal large
  have hc : ((CrookedMembers F).card : ℝ) ≤ (U : ℝ)*(n-1) := by
    have hc : ((CrookedMembers F).card : ℝ) ≤ (U : ℝ)*((N-2 : ℕ) : ℝ) := by exact_mod_cast cap
    rw [Nat.cast_sub (by omega : 2 ≤ N)] at hc
    rw [show n-1=(N : ℝ)-2 by dsimp [n]; ring]
    simpa only [Nat.cast_ofNat] using hc
  have two : (F.card : ℝ) ≤ (N.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    dsimp [slack,linear,n] at paid hc
    nlinarith only [bound,hc,paid]
  have asNat : F.card ≤ N.choose 2 := by exact_mod_cast two
  unfold B; omega

abbrev Omitters (N : ℕ) (F : Finset (Finset ℤ)) :=
  ∀ x ∈ Ground N, ∃ T ∈ CrookedMembers F, x ∉ T ∧ T.card ≤ 42

/-- A 41-point member, whether or not a progression, gives the sharper cap 1682(N-2). -/
theorem minimum41 {N : ℕ} {F : Finset (Finset ℤ)} {P : Finset ℤ}
    (lo : 18317 ≤ N) (legal : Legal (Ground N) F)
    (omits : Omitters N F) (large : ∀ S ∈ F, 41 ≤ S.card) (mem : P ∈ F) (size : P.card=41) :
    F.card ≤ B N := by
  by_cases prior : 18863 ≤ N
  · exact SmallOmitters.cover42 prior legal omits
  have cap := TwoTransversals20258.actual_member (by omega : 2≤N) (by omega) legal mem
    (Finset.card_pos.mp (by omega)) omits
  rw [size] at cap
  have lower : (18317 : ℝ) ≤ N := by exact_mod_cast lo
  exact finish (U:=1682) (a:=18316) (by omega) (by omega) legal large cap (by linarith only [lower])
    (by norm_num [slack,linear]) (by norm_num [linear])

/-- A pointwise omitter of size at most 42 suffices on every ground from 18765. -/
theorem cover42 {N : ℕ} {F : Finset (Finset ℤ)} (lo : 18765 ≤ N) (legal : Legal (Ground N) F)
    (omits : Omitters N F) : F.card ≤ B N := by
  by_cases prior : 18863 ≤ N
  · exact SmallOmitters.cover42 prior legal omits
  by_cases small : ∃ S ∈ F, S.card ≤ 40
  · obtain ⟨S,mem,sz⟩ := small
    exact FortyFourFamily20258.of_member (by omega) (by omega) legal mem omits (by omega)
  have large (S : Finset ℤ) (mem : S ∈ F) : 41 ≤ S.card := by
    by_contra! h; exact small ⟨S,mem,by omega⟩
  obtain ⟨P,hP,_,size⟩ := omits 1 ((mem_ground _ _).mpr ⟨le_rfl,by omega⟩)
  have mem := (Finset.mem_filter.mp hP).1
  have cap := TwoTransversals20258.actual_member (by omega : 2≤N) (by omega) legal mem
    (Finset.card_pos.mp (by have := large P mem; omega)) omits
  have smaller : (42-1)*P.card+1 ≤ 1723 := by omega
  have lower : (18765 : ℝ) ≤ N := by exact_mod_cast lo
  exact finish (U:=1723) (a:=18764) (by omega) (by omega) legal large
    (cap.trans (Nat.mul_le_mul_right _ smaller)) (by linarith only [lower])
    (by norm_num [slack,linear]) (by norm_num [linear])

#print axioms minimum41
#print axioms cover42
end
end JSP233.ShortLayer
