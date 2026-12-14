module

public import Erdos272.Core.N736.TwoMarksTriples

@[expose] public section
namespace JSP233.TwoMarksSieve
open RowSieve PairPool200000 NearAP36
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

private theorem index_bound {a h : ℕ} {ell : ℤ} {l : ℕ} (ha : 2≤a) (hh : 0<h)
    (cop : Int.gcd (h:ℤ) ell=1) (len : l+ExceptionLength a h≤a) :
    limit a ≤ (GoodIndex a h ell (Finset.Ico l (l+ExceptionLength a h))).card := by
  by_cases even : 2∣h
  · apply even_bound ha even len _ cop
    have le := Nat.le_of_dvd hh even
    have hcap := ceil_mono_denominator (a:=a) (by omega) (by decide : 0<2) hh le
    unfold ExceptionLength
    rw [ite_eq_right (by omega : h≠1)]
    omega
  · exact (Nat.sub_le_sub_left (unused ha hh even) _).trans (odd_bound even len cop)

private theorem first {S P : Finset ℤ} {p d : ℤ} (hd : 0<d) (hp : MaximalAPCore S P)
    (atP : APAt d p P) (grid : P=(Finset.range (MaxAPSize S)).image (fun i : ℕ => p+d*i))
    (lo : 12≤MaxAPSize S) (hi : MaxAPSize S≤15) :
    (S \ P).card*unit (MaxAPSize S) ≤ ((S \ P).biUnion (PointTriples S P)).card := by
  have price : unit (MaxAPSize S)≤limit (MaxAPSize S) := by
    generalize MaxAPSize S = a at lo hi ⊢
    interval_cases a <;> decide +kernel
  rw [Finset.card_biUnion (point_triples_disjoint S P)]
  calc
    _ = ∑ _x ∈ S \ P, unit (MaxAPSize S) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x hx
      rw [point_triples_card (Finset.mem_sdiff.mp hx).2]
      obtain ⟨n,l,len,paid⟩ := actual_point_index_certificate hd hp atP grid le_rfl hx
      exact price.trans ((index_bound (by omega) n.h_pos n.coprime len).trans paid)

private theorem separate (S P : Finset ℤ) :
    Disjoint ((S \ P).biUnion (PointTriples S P))
      (((S \ P).powersetCard 2).biUnion (Joined S P)) := by
  apply Finset.disjoint_left.mpr
  intro R h k
  obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp h
  obtain ⟨Q,hq,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨A,ha,hj⟩ := Finset.mem_biUnion.mp k
  have sub : A⊆{x} := by
    rw [←(Finset.mem_filter.mp hj).2]
    intro y hy
    obtain ⟨m,o⟩ := Finset.mem_sdiff.mp hy
    exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp m).resolve_right
      (fun h => o ((good_pair_data hq).1 h)))
  have := Finset.card_le_card sub
  rw [(Finset.mem_powersetCard.mp ha).2,Finset.card_singleton] at this
  omega

/-- One outside point and two outside points give disjoint collections.
The outside pair itself identifies its summand in the second union. -/
theorem source {S : Finset ℤ} (two : 2≤S.card)
    (lo : 12≤MaxAPSize S) (hi : MaxAPSize S≤15) :
    Defect S * unit (MaxAPSize S)+(Defect S).choose 2*2≤(Pool S).card := by
  obtain ⟨P,d,p,hd,sub,sz,hp,atP,grid⟩ := actual_source_core two
  let A := (S \ P).powersetCard 2
  have dis : (A : Set (Finset ℤ)).PairwiseDisjoint (Joined S P) := by
    intro Q _ R _ ne
    apply Finset.disjoint_left.mpr
    intro W a b
    exact ne ((Finset.mem_filter.mp a).2.symm.trans (Finset.mem_filter.mp b).2)
  have each (Q) (h : Q∈A) : 2≤(Joined S P Q).card := by
    obtain ⟨u,v⟩ := Finset.mem_powersetCard.mp h
    obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp v
    have ex := u (Finset.mem_insert_self _ _)
    have ey := u (show y∈({x,y} : Finset ℤ) by simp)
    rcases lt_or_gt_of_ne ne with xy|yx
    · exact joined hd hp atP grid lo hi xy ex ey
    rw [Finset.pair_comm]
    exact joined hd hp atP grid lo hi yx ey ex
  have cap : A.card*2≤(A.biUnion (Joined S P)).card := by
    rw [Finset.card_biUnion dis]
    exact (show A.card*2=∑ _Q∈A,2 by simp).le.trans (Finset.sum_le_sum each)
  have sub2 : A.biUnion (Joined S P) ⊆ Pool S := by
    intro Q h
    obtain ⟨R,_,r⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp r).1
  have sum := Nat.add_le_add (first hd hp atP grid lo hi) cap
  have price := (Finset.card_union_of_disjoint (separate S P)).ge.trans
    (Finset.card_le_card (Finset.union_subset (point_union_subset S P) sub2))
  have size : (S \ P).card=Defect S := by rw [Finset.card_sdiff_of_subset sub,sz]; rfl
  have digits : A.card=(Defect S).choose 2 := by unfold A; rw [Finset.card_powersetCard,size]
  rw [digits,size] at sum
  exact sum.trans price

#print axioms source
end
end JSP233.TwoMarksSieve
