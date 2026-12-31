module

public import Erdos272.Graded.N400.GradeRelay
import all Erdos272.Graded.N400.GradeDensePrefix

@[expose] public section
namespace JSP233.GradeCrowd
open StarCompletion GradeWindow GradeMass GradeBlock GradePacking
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39
open GradeRelay (Miss)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {N m v t : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T J K : Finset ℤ}

/-- The two uncovered pairs cost 318 each. After one is absorbed
by v, the additional leading term pays w+41 of the other. -/
def limit (n m v : ℕ) := (m+(v-2)^2+3)*(n+41)+318*v+(277-n)

/-- If two different intersections of size v-1 contain the root,
erase the root from both. The shortened secondary transversals pay
for their remaining overlap. -/
private theorem cores {w : ℕ} (tar : Price N m w) (law : Legal (Ground N) F)
    (cut : Cut N F m c T) (small : v<m) (big : 6≤v) (miss : Miss F c v)
    (hj : Cover N F J (rows w 1 1)) (hk : Cover N F K (rows w 1 1))
    (cj : c∈J) (ck : c∈K) (sj : J.card=v-1) (sk : K.card=v-1) (diff : J≠K) :
    mass F≤limit w m v := by
  have sparse := cut.sparse
  let D := F.filter fun S => c∉S ∧ (S∩J).Nonempty ∧ (S∩K).Nonempty
  have sub : D⊆F := Finset.filter_subset _ _
  have legal : Legal (Ground N) D :=
    ⟨fun S h => law.1 S (sub h),fun S h V u => law.2 S (sub h) V (sub u)⟩
  have erase {S U} (hs : S∈D) (hit : (S∩U).Nonempty) : (S∩U.erase c).Nonempty := by
    obtain ⟨x,hx⟩ := hit
    obtain ⟨i,j⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨i,Finset.mem_erase.mpr
      ⟨by rintro rfl; exact (Finset.mem_filter.mp hs).2.1 i,j⟩⟩⟩
  let k := (J.erase c∩K.erase c).card
  have left : (J.erase c).card=v-2 := by rw [Finset.card_erase_of_mem cj,sj]; omega
  have right : (K.erase c).card=v-2 := by rw [Finset.card_erase_of_mem ck,sk]; omega
  have lt : k<v-2 := by
    by_contra! too
    have a := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (left.le.trans too)
    have b := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (right.le.trans too)
    exact diff (by rw [←Finset.insert_erase cj,←Finset.insert_erase ck,←a,b])
  have inside : mass D≤joint w (v-1) (v-2) (v-2) k := by
    apply tar.split ((Nat.sub_le v 1).trans small.le) ((Nat.sub_le v 2).trans small.le) legal ((Finset.erase_subset ..).trans hj.inside)
      ((Finset.erase_subset ..).trans hk.inside) (fun _ h => erase h (Finset.mem_filter.mp h).2.2.1)
      (fun _ h => erase h (Finset.mem_filter.mp h).2.2.2) left.le right.le (by omega)
    intro x hx
    obtain ⟨U,h,cU,xU,len⟩ := miss x (Finset.mem_erase.mp (Finset.mem_inter.mp hx).1).1
    exact ⟨_,(Finset.erase_subset ..).trans (law.1 U h),fun e => xU (Finset.mem_erase.mp e).2,
      by rw [Finset.card_erase_of_mem cU]; omega,
      fun _ hu => erase hu (meets_of_mem law h ⟨c,cU⟩ _ (sub hu))⟩
  have ht := (actual_sparse_membership.mp cut.omitter).1
  have root := tar.root law (Finset.filter_subset (fun S => c∈S) F)
    (law.1 _ ht) cut.misses (fun _ h => (Finset.mem_filter.mp h).2)
    (fun _ h => meets_of_mem law ht (Finset.card_pos.mp (by rw [cut.size]; omega)) _
      (Finset.mem_filter.mp h).1) cut.size.le
  have paid : mass F≤m*(w+41)+318+joint w (v-1) (v-2) (v-2) k+rows w 1 1+rows w 1 1 := by
    refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add root inside) hj.cost) hk.cost)
    unfold mass D
    simp only [Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro V hv
    by_cases a : c∈V <;> by_cases b : (V∩J).Nonempty <;> by_cases e : (V∩K).Nonempty <;> simp [a,b,e]
  let y := v-2-k
  have fee : joint w (v-1) (v-2) (v-2) k≤(v-2)*((v-2)*(w+41)+318) := by
    unfold joint rows
    refine (Nat.add_le_add (Nat.sub_le _ _) (Nat.sub_le _ _)).trans ?_
    change k*((v-1)*(w+41)+318)+y*(y*(w+41)+318)≤_
    rw [show v-1=k+y+1 by omega,show v-2=k+y by omega]
    nlinarith only [Nat.mul_le_mul_left (k*(w+41)) (show 1≤y by omega)]
  apply paid.trans
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl fee) le_rfl) le_rfl).trans ?_
  simp only [rows, Nat.choose_eq_zero_of_lt (by decide : 1<2),Nat.zero_mul,Nat.one_mul,Nat.sub_zero]
  unfold limit
  nlinarith only [show 277≤w+(277-w) by omega,show v-2+2=v by omega]

private theorem middle {k : ℕ} (pos : 2≤k) (small : k≤v-3) (big : 6≤v) :
    rows N 1 m+joint N (v-1) (v-1) (v-1) k≤limit N m v := by
  unfold joint rows
  refine (Nat.add_le_add (Nat.sub_le _ _) (Nat.add_le_add (Nat.sub_le _ _) (Nat.sub_le _ _))).trans ?_
  let y := v-1-k
  have gain : k*(v-1)+y*y≤(v-2)^2+3 := by
    let a := k-2
    let b := y-2
    rw [show v-1=a+b+4 by omega,show v-2=a+b+3 by omega,show k=a+2 by omega,
      show y=b+2 by omega]
    nlinarith only [Nat.zero_le (a*b)]
  unfold limit
  change 1*(m*(N+41)+318)+(k*((v-1)*(N+41)+318)+y*(y*(N+41)+318))≤_
  nlinarith only [Nat.mul_le_mul_right (N+41) gain,show k+y+1=v by omega,Nat.zero_le (277-N)]

/-- Two applications of the large-pair lemma, the second avoiding a
chosen nonroot point of the first intersection. -/
theorem dense_at {w : ℕ} (tar : Price N m w) (law : Legal (Ground N) F)
    (cut : Cut N F m c T) (small : v<m) (big : 6≤v)
    (len : 4<t) (least : ∀ S∈F,t≤S.card)
    (many : threshold N m t 4<(before F (v+1)).card) :
    mass F≤limit w m v := by
  let A := before F (v+1)
  have sparse := cut.sparse
  have sub : A⊆CrookedMembers F := Finset.filter_subset _ _
  have inc : A⊆F := sub.trans (Finset.filter_subset _ _)
  have size (S) (h : S∈A) : S.card≤v := Nat.le_of_lt_succ (Finset.mem_filter.mp h).2
  have root (S) (h : S∈A) : c∈S := by
    have ht := size S h
    by_contra no
    have := cut.minimum S (actual_sparse_membership.mpr
      ⟨inc h,(Finset.mem_filter.mp (sub h)).2,by omega⟩) no
    omega
  have total : N<A.card := (show N≤threshold N m t 4 from Nat.le_add_right _ _).trans_lt many
  have miss : Miss F c v := by
    intro x hx
    by_contra! all
    have cap := skip law sub root hx
    have through (S) (h : S∈A) : x∈S := by
      by_contra no
      exact (size S h).not_gt (all S (inc h) (root S h) no)
    rw [Finset.filter_true_of_mem through] at cap
    omega
  by_contra! price
  have find (x : ℤ) (hx : x≠c) : ∃ J : Finset ℤ,c∈J ∧ x∉J ∧ J.card=v-1 ∧ Cover N F J (rows w 1 1) := by
    obtain ⟨P,hp,Q,hq,out,_,ne,large⟩ := large_pair law cut sub root (Or.inl rfl)
      (by exact len : kept 4<t) (fun _ h => least _ (inc h)) hx many
    have a := size P hp
    have b := size Q hq
    have lt := proper law (sub hp) (sub hq) ne
    have eq : (P∩Q).card=v-1 := by
      by_contra fail
      have z := clear_root_at tar law cut (by omega) small sub root size total hp hq
      exact price.not_ge (z.trans (middle (by omega) (by omega) big))
    exact ⟨P∩Q,Finset.mem_inter.mpr ⟨root _ hp,root _ hq⟩,
      fun h => out (Finset.mem_inter.mp h).1,eq,shared_at tar (by omega) law (inc hp) (inc hq)
        ⟨c,root _ hp⟩ ⟨c,root _ hq⟩ (by omega) (by omega) (by omega)⟩
  obtain ⟨J,cj,_,sj,hj⟩ := find (c+1) (by omega)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(J.erase c).card by rw [Finset.card_erase_of_mem cj];omega)
  obtain ⟨ne,jx⟩ := Finset.mem_erase.mp hx
  obtain ⟨K,ck,no,sk,hk⟩ := find x ne
  exact price.not_ge (cores tar law cut small big miss hj hk cj ck sj sk (by rintro rfl;exact no jx))

theorem dense (_lo : 400≤N) (hi : N≤720) (law : Legal (Ground N) F)
    (cut : Cut N F m c T) (small : v<m) (big : 6≤v)
    (len : 4<t) (least : ∀ S∈F,t≤S.card)
    (many : threshold N m t 4<(before F (v+1)).card) :
    mass F≤limit N m v :=
  dense_at (Price.usual hi) law cut small big len least many

end JSP233.GradeCrowd
