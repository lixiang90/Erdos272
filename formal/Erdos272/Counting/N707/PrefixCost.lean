module

public import Erdos272.Counting.N707.PrefixMass

@[expose] public section
namespace JSP233.PrefixCost
open StarCompletion SourceBridge208 FirstSparseCut20258 PrivatePairExistence Density41
open Dual1310Window (Cross)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Padding a transversal up to the chosen upper bound does not reduce
its allowance since each extra deduction is smaller than the new row. -/
theorem rows {N p u : ℕ} {F A : Finset (Finset ℤ)} {P : Finset ℤ}
    (law : Legal (Ground N) F) (inc : A⊆F) (hi : N≤720)
    (sub : P⊆Ground N) (meet : ∀ S∈A,(S∩P).Nonempty)
    (len : P.card≤p) (limit : p≤N)
    (secondary : ∀ x∈P,∃ Q⊆Ground N,x∉Q ∧ Q.card≤u ∧ ∀ S∈A,(S∩Q).Nonempty) :
    (∑ S∈A,min 5 (Defect S))+p.choose 2*u ≤ p*(u*(N+41)+318) := by
  induction p, len using Nat.le_induction with
  | base => exact PrefixMass.double law inc hi sub meet secondary
  | succ p _ ih =>
    have add := Nat.mul_le_mul_right u (show p≤N+41 by omega)
    rw [Nat.mul_comm (N+41)] at add
    rw [show (p+1).choose 2=p+p.choose 2 from by simpa using Nat.choose_succ_succ p 1,
      Nat.add_mul,Nat.succ_mul]
    have := ih (by omega)
    omega

/-- Splitting at the common part J loses some cross terms in the
triangular deductions. The area saving (j-1)(y-1) covers them. -/
private theorem join {m j v W : ℕ}
    (hj : 1≤j) (jv : j<v) (vm : v≤m) (big : 2*m≤W) :
    j*(m*W+318)+(v-j)*((m-j)*W+318)+(v-1).choose 2*(m-1) ≤
    (v*(m-1)+1)*W+v*318+j.choose 2*m+(v-j).choose 2*(m-j) := by
  have a : 0≤(j:ℝ)-1 := by exact_mod_cast (sub_nonneg.mpr (show (1:ℝ)≤j by exact_mod_cast hj))
  have b : 0≤(v:ℝ)-j-1 := by
    have : (j:ℝ)+1≤v := by exact_mod_cast jv
    linarith only [this]
  have d : 0≤(W:ℝ)-(m-1)-((v:ℝ)-j)/2 := by
    have l : (v:ℝ)≤m := by exact_mod_cast vm
    have g : 2*(m:ℝ)≤W := by exact_mod_cast big
    linarith only [l,g,Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) m]
  apply (Nat.cast_le (α:=ℝ)).mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_choose_two,Nat.cast_sub jv.le,
    Nat.cast_sub (by omega : j≤m),Nat.cast_sub (by omega : 1≤m),Nat.cast_sub (by omega : 1≤v),
    Nat.cast_one,Nat.cast_ofNat]
  linarith only [mul_nonneg (mul_nonneg a b) d,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) a]

def ordinary (N m t : ℕ) := (t*(m-1)+1)*(N+41)+t*318-(t-1).choose 2*(m-1)
def crossed (N m v s : ℕ) := (m+s*(v-1))*(N+41)+(s+1)*318-s.choose 2*(v-1)

theorem simple {N m v : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {X T : Finset ℤ}
    (legal : Legal (Ground N) F) (cut : Cut N F m c X) (small : N≤720)
    (mem : T∈F) (pos : 2≤T.card) (leftCap : T.card≤v) (vm : v≤m) (sub : A⊆F) :
    (∑ S∈A,min 5 (Defect S))≤ordinary N m v := by
  classical
  let f := fun S => min 5 (Defect S)
  let W := N+41
  have enough : 2*m≤N := by have := cut.sparse; omega
  have meet {P : Finset ℤ} (hp : P∈F) (ne : P.Nonempty) {S} (hs : S∈A) :
      (S∩P).Nonempty := by
    by_cases eq : S=P
    · simpa [eq] using ne
    exact isAP_nonempty (legal.2 S (sub hs) P hp eq)
  have nt := Finset.card_pos.mp (show 0<T.card by omega)
  obtain ⟨z,hz⟩ := nt
  obtain ⟨U,hu,uz,size⟩ := cut.crooked z (legal.1 T mem hz)
  have hit := (Finset.mem_filter.mp hu).1
  let J := T∩U
  let j := J.card
  have non : J.Nonempty := isAP_nonempty (legal.2 T mem U hit (by rintro rfl; exact uz hz))
  have jp : 0<j := Finset.card_pos.mpr non
  have tj : J⊆T := Finset.inter_subset_left
  have uj : J⊆U := Finset.inter_subset_right
  have jr : j<v := by
    have lt : j<T.card := Finset.card_lt_card ⟨tj,fun s => uz (uj (s hz))⟩
    omega
  let pred := fun S : Finset ℤ => (S∩J).Nonempty
  let D := A.filter (fun S => ¬pred S)
  have covered : (∑ S∈A.filter pred,f S)+j.choose 2*m≤j*(m*W+318) := by
    apply rows legal ((Finset.filter_subset _ _).trans sub) small (tj.trans (legal.1 _ mem))
      (fun _ hs => (Finset.mem_filter.mp hs).2) le_rfl (by omega)
    intro x hx
    obtain ⟨P,hp,miss,low⟩ := cut.crooked x (legal.1 T mem (tj hx))
    have h := (Finset.mem_filter.mp hp).1
    have ne : P.Nonempty := (isAP_nonempty (legal.2 P h T mem (by rintro rfl; exact miss (tj hx)))).mono
      Finset.inter_subset_left
    exact ⟨P,legal.1 P h,miss,low,fun _ hs => meet h ne (Finset.mem_filter.mp hs).1⟩
  have away {P : Finset ℤ} (hp : P∈F) (ne : P.Nonempty) {S} (hs : S∈D) :
      (S∩(P\J)).Nonempty := by
    obtain ⟨h,out⟩ := Finset.mem_filter.mp hs
    obtain ⟨x,hx⟩ := meet hp ne h
    obtain ⟨s,p⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨s,Finset.mem_sdiff.mpr ⟨p,fun e => out ⟨x,Finset.mem_inter.mpr ⟨s,e⟩⟩⟩⟩⟩
  have rest : (∑ S∈D,f S)+(v-j).choose 2*(m-j)≤(v-j)*((m-j)*W+318) := by
    apply rows legal ((Finset.filter_subset _ _).trans sub) small
      (Finset.sdiff_subset.trans (legal.1 T mem)) (fun _ hs => away mem ⟨z,hz⟩ hs)
      (by rw [Finset.card_sdiff_of_subset tj]; exact Nat.sub_le_sub_right leftCap _) (by omega)
    intro x hx
    have miss : x∉U\J := fun hy => (Finset.mem_sdiff.mp hx).2
      (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hy).1⟩)
    exact ⟨U\J,Finset.sdiff_subset.trans (legal.1 U hit),miss,
      by rw [Finset.card_sdiff_of_subset uj];exact Nat.sub_le_sub_right size _,
      fun _ hs => away hit (non.mono uj) hs⟩
  have bill := join jp jr vm (show 2*m≤W by unfold W;omega)
  change (∑ S∈A,f S)≤(v*(m-1)+1)*W+v*318-(v-1).choose 2*(m-1)
  rw [←Finset.sum_filter_add_sum_filter_not A pred f]
  let a := ∑ S∈A.filter pred,f S
  let d := ∑ S∈D,f S
  change a + _ ≤ _ at covered
  change d + _ ≤ _ at rest
  change a + d ≤ _
  omega

theorem cross {N m v p : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {T V : Finset ℤ}
    (legal : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤720)
    (pos : 2≤m) (cross : Cross N F c v)
    (mem : V∈F) (ne : V.Nonempty) (size : (V.erase c).card≤p) (limit : p≤N) (sub : A⊆F) :
    (∑ S∈A,min 5 (Defect S))≤crossed N m v p := by
  classical
  let f := fun S => min 5 (Defect S)
  let W := N+41
  have meet {P : Finset ℤ} (hp : P∈F) (ne : P.Nonempty) {S} (hs : S∈A) :
      (S∩P).Nonempty := by
    by_cases eq : S=P
    · simpa [eq] using ne
    exact isAP_nonempty (legal.2 S (sub hs) P hp eq)
  have ht := (actual_sparse_membership.mp cut.omitter).1
  let D := A.filter fun S => c∉S
  have through : (∑ S∈A.filter (fun S => c∈S),f S)≤m*W+318 :=
    ShortPanel.sharp_five legal ((Finset.filter_subset _ _).trans sub)
      hi (legal.1 T ht) cut.misses (fun _ hs => (Finset.mem_filter.mp hs).2)
      (fun _ hs => meet ht (Finset.card_pos.mp (by rw [cut.size];omega))
        (Finset.mem_filter.mp hs).1) cut.size.le
  have away {P : Finset ℤ} (hp : P∈F) (non : P.Nonempty) {S} (hs : S∈D) :
      (S∩P.erase c).Nonempty := by
    obtain ⟨h,out⟩ := Finset.mem_filter.mp hs
    obtain ⟨y,hy⟩ := meet hp non h
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hy
    exact ⟨y,Finset.mem_inter.mpr ⟨a,Finset.mem_erase.mpr ⟨by rintro rfl; exact out a,b⟩⟩⟩
  have rest : (∑ S∈D,f S)+p.choose 2*(v-1)≤p*((v-1)*W+318) := by
    apply rows legal ((Finset.filter_subset _ _).trans sub) hi
      ((Finset.erase_subset c V).trans (legal.1 _ mem)) (fun _ hs => away mem ne hs) size limit
    intro x hx
    obtain ⟨nx,hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨P,hP,root,miss,short⟩ := cross x (legal.1 V mem hx) nx
    exact ⟨P.erase c,(Finset.erase_subset c P).trans (legal.1 _ hP),
      fun hy => miss (Finset.mem_erase.mp hy).2,
      by rw [Finset.card_erase_of_mem root]; omega, fun _ hs => away hP ⟨c,root⟩ hs⟩
  change (∑ S∈A,f S)≤(m+p*(v-1))*W+(p+1)*318-p.choose 2*(v-1)
  rw [←Finset.sum_filter_add_sum_filter_not A (fun S => c∈S) f,Nat.add_mul,Nat.mul_assoc,
    Nat.succ_mul]
  rw [Nat.mul_add] at rest
  unfold D at rest
  omega

#print axioms simple
#print axioms cross
end JSP233.PrefixCost
