module

public import Erdos272.Counting.N1600.SpikePair

@[expose] public section
namespace JSP233.SpikeMass
open SpikeWeight (base peaks extra)
open StarCompletion SourceBridge208 FirstSparseCut20258
open scoped Classical BigOperators
set_option autoImplicit false

private theorem spread {u v : ℕ} {A : Finset (Finset ℤ)} {P : Finset ℤ}
    (meet : ∀ S∈A,(S∩P).Nonempty) (len : P.card≤u) (f : Finset ℤ → ℕ)
    (point : ∀ x∈P,(∑ S∈A.filter (fun S => x∈S),f S)≤v) : (∑ S∈A,f S)≤u*v := by
  have total := FullSurplus65968.weighted_hits A id P f len point
  apply le_trans (le_of_eq (Finset.sum_congr rfl ?_)) total
  intro S hs
  rw [ite_eq_left (show (id S ∩ P).Nonempty from meet S hs)]

def tax (ps : List (ℕ × ℕ)) := 2*(ps.map Prod.snd).sum

def bonus (k r : ℕ) := base k+(tax (peaks k)+(r-2))/(r-1)

/-- A fixed anchor sees at most two other sites at each distance. -/
private theorem total_extra (P : Finset ℤ) (x : ℤ) (ps : List (ℕ × ℕ)) :
    (∑ y∈P,extra (y-x).natAbs ps)≤tax ps := by
  induction ps with
  | nil => simp [extra,tax]
  | cons t ps ih =>
    let D := P.filter fun y => (y-x).natAbs=t.1
    have sub : D⊆{x+(t.1:ℤ),x-(t.1:ℤ)} := by
      intro y hy
      have := (Finset.mem_filter.mp hy).2
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    have two : D.card≤2 := (Finset.card_le_card sub).trans (by
      apply (Finset.card_insert_le ..).trans
      rw [Finset.card_singleton])
    have step := Nat.mul_le_mul_right t.2 two
    simp only [extra,tax,List.map_cons,List.sum_cons,Finset.sum_add_distrib,←Finset.sum_filter,
      Finset.sum_const,smul_eq_mul,Nat.mul_add] at ih ⊢
    exact Nat.add_le_add step ih

private theorem second {x : ℤ} {u W k : ℕ} {A : Finset (Finset ℤ)} {P : Finset ℤ}
    (meet : ∀ S∈A,(S∩P).Nonempty) (len : P.card≤u) (f : Finset ℤ → ℕ)
    (point : ∀ y∈P,(∑ S∈A.filter (fun S => y∈S),f S)≤W+extra (y-x).natAbs (peaks k)) :
    (∑ S∈A,f S)≤u*W+tax (peaks k) := by
  have pay (S) (hs : S∈A) : f S≤∑ y∈P, if y∈S then f S else 0 := by
    obtain ⟨y,hy⟩ := meet S hs
    obtain ⟨ys,yp⟩ := Finset.mem_inter.mp hy
    simpa only [ite_eq_left ys] using Finset.single_le_sum
      (f:=fun y => if y∈S then f S else 0) (fun _ _ => Nat.zero_le _) yp
  apply (Finset.sum_le_sum pay).trans
  rw [Finset.sum_comm]
  simp only [←Finset.sum_filter]
  apply (Finset.sum_le_sum point).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ len) (total_extra P x _)

private theorem rounded {v r k : ℕ} (low : 2≤r) :
    v*tax (peaks k)≤(v*(r-1)+1)*((tax (peaks k)+(r-2))/(r-1)) := by
  let t := tax (peaks k)
  have bound : t≤(r-1)*((t+(r-2))/(r-1)) := by
    have := Nat.div_add_mod (t+(r-2)) (r-1)
    have := Nat.mod_lt (t+(r-2)) (show 0<r-1 by omega)
    omega
  rw [Nat.add_mul,Nat.mul_assoc]
  exact (Nat.mul_le_mul_left v bound).trans (Nat.le_add_right ..)

/-- Separate the members meeting the intersection J of two small transversals.
Every other member meets both disjoint differences. The total number of
anchor pairs needed is at most j*r+(v-j)*(r-j), where 1 ≤ j < v ≤ r. -/
theorem mass {N a k m r v : ℕ} {A F : Finset (Finset ℤ)} {c : ℤ} {T X : Finset ℤ}
    (legal : Legal (Ground N) F) (cut : Cut N F m c X) (sub : A⊆F)
    (mem : T∈F) (pos : 2≤T.card) (leftCap : T.card≤v)
    (up : m≤r) (small : N≤1700) (lowR : 2≤r) (_short : ∀ S∈A,MaxAPSize S≤a) :
    (∑ S∈A,min k (Defect S))≤(v*(r-1)+1)*(N+bonus k r) := by
  classical
  let f := fun S => min k (Defect S)
  let W := N+base k
  have paired {C : Finset (Finset ℤ)} {x y : ℤ} (inc : C⊆A)
      (left : ∀ S∈C,x∈S) (right : ∀ S∈C,y∈S) (ne : x≠y) : (∑ S∈C,f S)≤W+extra (y-x).natAbs (peaks k) := by
    have law : Legal (Ground N) C := ⟨fun S hs => legal.1 S (sub (inc hs)),
      fun S hs U hu => legal.2 S (sub (inc hs)) U (sub (inc hu))⟩
    rcases lt_or_gt_of_ne ne with h|h
    · rw [show (y-x).natAbs=(y-x).toNat by omega]
      exact SpikePair.pair_mass law h left right small
    · rw [show (y-x).natAbs=(x-y).toNat by omega]
      exact SpikePair.pair_mass law h right left small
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
  have covered : (∑ S∈A.filter pred,f S)≤j*(r*W+tax (peaks k)) := by
    apply spread (P:=J) (fun _ hs => (Finset.mem_filter.mp hs).2) le_rfl
    intro x hx
    obtain ⟨P,hp,miss,low⟩ := cut.crooked x (legal.1 T mem (tj hx))
    have h := (Finset.mem_filter.mp hp).1
    have ne : P.Nonempty := (isAP_nonempty (legal.2 P h T mem (by rintro rfl; exact miss (tj hx)))).mono
      Finset.inter_subset_left
    apply second (x:=x) (fun _ hs => meet h ne (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1) (low.trans up)
    intro y hy
    apply paired (x:=x) (y:=y) (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1).1)
      (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2)
      (fun _ hs => (Finset.mem_filter.mp hs).2)
    rintro rfl
    exact miss hy
  have away {P : Finset ℤ} (hp : P∈F) (ne : P.Nonempty) {S} (hs : S∈D) :
      (S∩(P\J)).Nonempty := by
    obtain ⟨h,out⟩ := Finset.mem_filter.mp hs
    obtain ⟨x,hx⟩ := meet hp ne h
    obtain ⟨s,p⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨s,Finset.mem_sdiff.mpr ⟨p,fun e => out ⟨x,Finset.mem_inter.mpr ⟨s,e⟩⟩⟩⟩⟩
  have rest : (∑ S∈D,f S)≤(v-j)*((r-j)*W+tax (peaks k)) := by
    apply spread (fun _ hs => away mem ⟨z,hz⟩ hs) (by rw [Finset.card_sdiff_of_subset tj]; exact Nat.sub_le_sub_right leftCap _)
    intro x hx
    apply second (x:=x) (fun _ hs => away hit (non.mono uj) (Finset.mem_filter.mp hs).1)
      (by rw [Finset.card_sdiff_of_subset uj]; exact Nat.sub_le_sub_right (size.trans up) _)
    intro y hy
    apply paired (x:=x) (y:=y) (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1).1)
      (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2)
      (fun _ hs => (Finset.mem_filter.mp hs).2)
    rintro rfl
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hy).1⟩)
  have bound : j*r+(v-j)*(r-j)≤v*(r-1)+1 := by
    have jr' : j≤r := by
      have := Finset.card_le_card uj
      change j≤U.card at this
      omega
    have eq : j+(v-j)=v := by omega
    have diff : j+(v-j)≤j*(v-j)+1 := by
      have t := Nat.mul_le_mul_left (j-1) (show 1≤v-j by omega)
      have e := congrArg (fun x => x*(v-j)) (show j-1+1=j by omega)
      simp only [Nat.add_mul,Nat.one_mul] at e
      omega
    have e := congrArg (fun x => x*r) eq
    have e' := congrArg (fun x => (v-j)*x) (show j+(r-j)=r by omega)
    have e'' := congrArg (fun x => v*x) (show r-1+1=r by omega)
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at e e' e''
    rw [Nat.mul_comm (v-j) j] at e'
    omega
  have cap := Nat.mul_le_mul_right W bound
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at cap
  rw [←Finset.sum_filter_add_sum_filter_not A pred f]
  have taxCap := rounded (k:=k) (v:=v) lowR
  have splitTax := congrArg (fun i => i*tax (peaks k)) (show j+(v-j)=v by omega)
  rw [Nat.add_mul] at splitTax
  rw [Nat.mul_add] at covered rest
  rw [bonus,←Nat.add_assoc,Nat.mul_add (v*(r-1)+1)]
  apply (Nat.add_le_add covered rest).trans
  dsimp only [W] at *
  omega

#print axioms mass
end JSP233.SpikeMass
