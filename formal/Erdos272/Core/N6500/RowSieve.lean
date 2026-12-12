module

public import Erdos272.Core.N6500.RowParity

@[expose] public section
namespace JSP233.RowSieve
open StarCompletion APGeometry SourceBridge208 IntrinsicTriples208
open IndexedCorePairs200000 ActualCorePairs200000 PrimePairEvents200000
open PairUnionSieve200000 PairEventCount200000 PrimePairResidue200000 CoreUnionSource200000
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- When 2 divides the denominator the exceptional interval can be enlarged
to half the core. Its own residue counts save at least the same overlap. -/
private theorem even_bound {a h l b : ℕ} {ell : ℤ} (ha : 2≤a) (even : 2∣h)
    (len : l+b≤a) (size : b≤(a+1)/2) (cop : Int.gcd (h:ℤ) ell=1) :
    limit a ≤ (GoodIndex a h ell (Finset.Ico l (l+b))).card := by
  let t := (a+1)/2
  let i := min l (a-t)
  have sub : Finset.Ico l (l+b) ⊆ Finset.Ico i (i+t) := by
    intro x hx
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hx
    apply Finset.mem_Ico.mpr
    dsimp only [i,t]
    omega
  have active : Primes a h⊆(AllPrimes a).erase 2 := by
    intro q hq
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact (Finset.mem_filter.mp hq).2.2 even,
      active_primes_subset a h hq⟩
  have charge : (∑ q∈Primes a h,(Weight a q - (t/q).choose 2)) ≤
      ∑ q∈(AllPrimes a).erase 2, fee a q := by
    apply le_trans _ (Finset.sum_le_sum_of_subset active)
    apply Finset.sum_le_sum
    intro q hq
    unfold fee
    rw [←Nat.div_div_eq_div_mul]
    exact Nat.sub_le_sub_left (Nat.choose_le_choose 2 (Nat.div_le_div_right (by dsimp [t]; omega))) _
  apply le_trans _ ((first_order_sieve (a:=a) (l:=i) (b:=t) (by dsimp [i,t]; omega) cop).trans
    (Finset.card_le_card ?_))
  · have ew : Weight a 2=t.choose 2 := by unfold Weight t; rw [show a+2-1=a+1 by omega]
    unfold limit
    rw [ew]
    exact Nat.sub_le_sub_left charge _
  · intro Q hQ
    obtain ⟨pow,notin,prim⟩ := Finset.mem_filter.mp hQ
    exact Finset.mem_filter.mpr ⟨pow,fun h => notin (h.trans sub),prim⟩

private theorem increasing {b c : ℕ} (le : b≤c) :
    b.choose 2-(b/2).choose 2 ≤ c.choose 2-(c/2).choose 2 := by
  induction c,le using Nat.le_induction with
  | base => exact le_rfl
  | succ c _ ih =>
    have h := Nat.choose_le_choose 2 (show (c+1)/2≤c/2+1 by omega)
    rw [Nat.choose_succ_succ,Nat.choose_one_right] at h
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    norm_num only [Nat.reduceSucc] at h ⊢
    omega

private theorem unused {a h : ℕ} (ha : 2≤a) (hh : 0<h) (odd : ¬2∣h) :
    let b := ExceptionLength a h
    (∑ q∈(Primes a h).erase 2,fee a q)+(b.choose 2-(b/2).choose 2) ≤
      ∑ q∈(AllPrimes a).erase 2,fee a q := by
  let b := ExceptionLength a h
  let A := (Primes a h).erase 2
  let U := (AllPrimes a).erase 2
  have sub : A⊆U := Finset.erase_subset_erase _ (active_primes_subset a h)
  have init : (∑ q∈A,fee a q) ≤ ∑ q∈U,fee a q := Finset.sum_le_sum_of_subset sub
  change (∑ q∈A,fee a q)+(b.choose 2-(b/2).choose 2) ≤ ∑ q∈U,fee a q
  by_cases one : h=1
  · simpa [b,ExceptionLength,one] using init
  let p := h.minFac
  have prime : p.Prime := Nat.minFac_prime one
  have div : p∣h := Nat.minFac_dvd h
  have le := Nat.le_of_dvd hh div
  have cap : b≤(a+h-1)/h := by simp only [b,ExceptionLength,ite_eq_right one]; exact min_le_right _ _
  by_cases small : p<a
  swap
  · have short := cap.trans (ceil_le_one hh (by omega))
    have z : b.choose 2=0 := Nat.choose_eq_zero_of_lt (by omega)
    rwa [z,Nat.zero_sub,Nat.add_zero]
  have member : p∈U := Finset.mem_erase.mpr ⟨by rintro eq; exact odd (eq ▸ div),
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr small,prime⟩⟩
  have missing : p∉A := fun m => (Finset.mem_filter.mp (Finset.mem_erase.mp m).2).2.2 div
  have total : (∑ q∈insert p A,fee a q) ≤ ∑ q∈U,fee a q :=
    Finset.sum_le_sum_of_subset (Finset.insert_subset_iff.mpr ⟨member,sub⟩)
  rw [Finset.sum_insert missing,add_comm] at total
  apply le_trans _ total
  apply Nat.add_le_add_left
  have hb := cap.trans (ceil_mono_denominator (by omega) prime.pos hh le)
  apply (increasing hb).trans
  unfold fee Weight
  apply Nat.sub_le_sub_left
  apply Nat.choose_le_choose
  rw [Nat.mul_comm 2 p,←Nat.div_div_eq_div_mul]
  exact Nat.div_le_div_right (Nat.div_le_div_right (by have := prime.pos; omega))

theorem source {S : Finset ℤ} (two : 2≤S.card) :
    Defect S*limit (MaxAPSize S)≤(Pool S).card := by
  apply actual_defect_source_of_index_bound two
  intro h hh ell cop l len
  have ha := two_le_maxAPSize two
  by_cases even : 2∣h
  · apply even_bound ha even len _ cop
    have le := Nat.le_of_dvd hh even
    have hcap := ceil_mono_denominator (a:=MaxAPSize S) (by omega) (by decide : 0<2) hh le
    unfold ExceptionLength
    rw [ite_eq_right (by omega : h≠1)]
    omega
  · exact (Nat.sub_le_sub_left (unused ha hh even) _).trans (odd_bound even len cop)

#print axioms source
end
end JSP233.RowSieve
