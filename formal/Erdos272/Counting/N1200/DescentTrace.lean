module

public import Erdos272.Counting.N1200.DescentExterior

@[expose] public section
namespace JSP233.DescentTrace
open DescentPrice (price fee bill)
open PrimitiveWindow (paid_sites disjoint_sites reindex total)
open StarCompletion APGeometry APCount41 EdgeWindow SourceBridge208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

private theorem incompatible {x y : ℤ} {S T : Finset ℤ} {g h : ℕ}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (hx : x∈S∩T) (hy : y∈S∩T)
    (absent : Missing x y g S h) (full : Reach x y h T) (ap : IsAP (S∩T)) : False := by
  obtain ⟨no,d,e,D,E,rfl⟩ := absent
  obtain ⟨_,_,lattice⟩ := actual_step ap
  have div {u : ℕ} (inc : Contains x y g S u) (du : Nat.gcd d e∣u) : Step (S∩T)∣u := by
    apply step_dvd gap gp lattice hx inc.1
    intro w l r m
    exact Finset.mem_inter.mpr ⟨inc.2 w l r m,full.mono du w l r m⟩
  have step := Nat.dvd_gcd (div D (Nat.gcd_dvd_left d e)) (div E (Nat.gcd_dvd_right d e))
  apply no
  intro w l r m
  exact (Finset.mem_inter.mp ((fill lattice hx hy).mono step w l r m)).1

/-- At each denominator pay the primitive sites only if a change of step
actually occurs there. Missing gcds are bounded separately. -/
theorem occupied (k : ℕ) (kp : 2≤k) {g : ℕ} {x y : ℤ} {A : Finset (Finset ℤ)} {W : Finset ℤ}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (sub : ∀ S∈A,S⊆W)
    (left : ∀ S∈A,x∈S) (right : ∀ S∈A,y∈S) (bad : ∀ S∈A,¬IsAP S)
    (pair : ∀ S∈A,∀ T∈A,S≠T → IsAP (S∩T))
    (seen : ∀ S∈A,∀ z∈S,∃ d, Contains x y g S d ∧ (d:ℤ)∣z-x ∧ Reach x z d S) :
    k*A.card≤W.card+bill k g := by
  classical
  let fail (q p : ℕ) (side : Bool) := A.filter (fun S => Break x y S (g/q*p) p side)
  let tails (q p : ℕ) := fail q p true ∪ fail q p false
  let missing (q : ℕ) := A.filter (fun S => Missing x y g S (g/q))
  let extra (q : ℕ) := q.primeFactors.biUnion (tails q)
  let block (q : ℕ) := missing q ∪ extra q
  have cover : A⊆g.divisors.biUnion block := by
    intro S hs
    obtain ⟨t,tg,ev⟩ := obstruction gp (left S hs) (bad S hs) (seen S hs)
    rcases ev with h|⟨p,pt,side,h⟩
    · have div := Nat.dvd_of_mem_divisors tg
      refine Finset.mem_biUnion.mpr ⟨g/t,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd div,gp.ne'⟩,
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs,?_⟩)⟩
      rw [Nat.div_div_self div gp.ne']
      exact h
    obtain ⟨q,hq,hp,eq⟩ := reindex gp tg pt
    rw [←eq] at h
    refine Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_union.mpr ?_⟩)⟩
    cases side
    · exact .inr (Finset.mem_filter.mpr ⟨hs,h⟩)
    · exact .inl (Finset.mem_filter.mpr ⟨hs,h⟩)
  have head := Nat.mul_le_mul_left k ((Finset.card_le_card cover).trans Finset.card_biUnion_le)
  apply head.trans
  apply le_trans _ (Nat.add_le_add_right (distinct gap gp W) (bill k g))
  unfold bill
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  have qg := Nat.dvd_of_mem_divisors hq
  have low : (missing q).card≤1 := by
    apply Finset.card_le_one.mpr
    intro S hs T ht
    obtain ⟨s,a⟩ := Finset.mem_filter.mp hs
    obtain ⟨r,b⟩ := Finset.mem_filter.mp ht
    by_contra ne
    exact unique_missing gap gp (Finset.mem_inter.mpr ⟨left S s,left T r⟩)
      (Finset.mem_inter.mpr ⟨right S s,right T r⟩) a b (pair S s T r ne)
  have size := (Finset.card_union_le (missing q) (extra q)).trans (Nat.add_le_add_right low _)
  change (block q).card ≤ 1+(extra q).card at size
  have point (p) (hp : p∈q.primeFactors) : (tails q p).card≤2 ∧
      (p=2 → (tails q p).card≤(outside x y g q W).card) := by
    have div : g/q*p∣g := (Nat.mul_dvd_mul_left (g/q) (Nat.dvd_of_mem_primeFactors hp)).trans
      (dvd_of_eq (Nat.div_mul_cancel qg))
    have one (side) : (fail q p side).card≤1 := by
      apply Finset.card_le_one.mpr
      intro S hs T ht
      obtain ⟨s,a⟩ := Finset.mem_filter.mp hs
      obtain ⟨r,b⟩ := Finset.mem_filter.mp ht
      by_contra ne
      exact unique_break gap gp (Finset.mem_inter.mpr ⟨left S s,left T r⟩)
        div (dvd_mul_left _ _) a b (pair S s T r ne)
    have cap := Finset.card_union_le (fail q p true) (fail q p false)
    refine ⟨cap.trans (Nat.add_le_add (one true) (one false)),?_⟩
    rintro rfl
    have a := one true
    have b := one false
    apply cap.trans
    let H := outside x y g q W
    have pos : 0<g/q := Nat.div_pos (Nat.le_of_dvd gp qg) (Nat.pos_of_dvd_of_pos qg gp)
    by_cases yes : (fail q 2 true).Nonempty
    · obtain ⟨S,hs⟩ := yes
      obtain ⟨mem,br⟩ := Finset.mem_filter.mp hs
      have hi : y+↑(g/q*2)∈H := Finset.mem_filter.mpr ⟨sub S mem (beyond gap gp div br),Or.inr rfl⟩
      by_cases no : (fail q 2 false).Nonempty
      · obtain ⟨T,ht⟩ := no
        obtain ⟨inc,test⟩ := Finset.mem_filter.mp ht
        have lo : x-↑(g/q*2)∈H := Finset.mem_filter.mpr ⟨sub T inc (beyond gap gp div test),Or.inl rfl⟩
        exact (Nat.add_le_add a b).trans (Finset.one_lt_card.mpr ⟨_,lo,_,hi,by omega⟩)
      rw [Finset.not_nonempty_iff_eq_empty.mp no,Finset.card_empty,Nat.add_zero]
      exact a.trans (Finset.card_pos.mpr ⟨_,hi⟩)
    rw [Finset.not_nonempty_iff_eq_empty.mp yes,Finset.card_empty,Nat.zero_add]
    by_cases no : (fail q 2 false).Nonempty
    · obtain ⟨T,ht⟩ := no
      obtain ⟨inc,test⟩ := Finset.mem_filter.mp ht
      have lo : x-↑(g/q*2)∈H := Finset.mem_filter.mpr ⟨sub T inc (beyond gap gp div test),Or.inl rfl⟩
      exact b.trans (Finset.card_pos.mpr ⟨_,lo⟩)
    rw [Finset.not_nonempty_iff_eq_empty.mp no,Finset.card_empty]; exact Nat.zero_le _
  have many : (extra q).card≤∑ p∈q.primeFactors,(tails q p).card := Finset.card_biUnion_le
  have high (D : Finset ℕ) (sub : D⊆q.primeFactors) :
      (∑ p∈D,(tails q p).card)≤2*D.card := by
    rw [Nat.mul_comm,←smul_eq_mul,←Finset.sum_const]
    exact Finset.sum_le_sum (fun p hp => (point p (sub hp)).1)
  unfold price fee
  by_cases ne : (extra q).Nonempty
  · obtain ⟨S,hs⟩ := ne
    obtain ⟨p,hp,ev⟩ := Finset.mem_biUnion.mp hs
    have full : S∈A ∧ Reach x y (g/q) S := by
      have pos := (Nat.prime_of_mem_primeFactors hp).pos
      rcases Finset.mem_union.mp ev with u|u <;>
        obtain ⟨m,mid,_⟩ := Finset.mem_filter.mp u <;>
        rw [Nat.mul_div_cancel _ pos] at mid <;> exact ⟨m,mid⟩
    have none : missing q=∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro T ht
      obtain ⟨mem,absent⟩ := Finset.mem_filter.mp ht
      have ne : T≠S := fun eq => absent.1 (eq.symm ▸ full.2)
      exact incompatible gap gp (Finset.mem_inter.mpr ⟨left T mem,left S full.1⟩)
        (Finset.mem_inter.mpr ⟨right T mem,right S full.1⟩) absent full.2 (pair T mem S full.1 ne)
    have pts := paid_sites (W:=segment x y W) gap gp qg (fun w l u m =>
      Finset.mem_filter.mpr ⟨sub S full.1 (full.2 w l u m),by omega⟩)
    change k*(missing q ∪ extra q).card ≤ _
    rw [none,Finset.empty_union]
    have fullCap : (extra q).card≤2*q.primeFactors.card := many.trans (high _ (Finset.Subset.refl _))
    have cap := Nat.mul_le_mul_left k fullCap
    by_cases even : 2∣q
    · have two : 2∈q.primeFactors := Nat.mem_primeFactors.mpr
        ⟨by decide,even,(Nat.pos_of_dvd_of_pos qg gp).ne'⟩
      have rem := high _ (Finset.erase_subset 2 q.primeFactors)
      rw [Finset.card_erase_of_mem two] at rem
      have extraCap := (point 2 two).2 rfl
      have mult : k*(extra q).card+2≤k*(2*q.primeFactors.card)+(outside x y g q W).card := by
        by_cases eq : (extra q).card=2*q.primeFactors.card
        · rw [eq]
          have h := Finset.sum_erase_add _ (fun p => (tails q p).card) two
          have := Finset.card_pos.mpr (show q.primeFactors.Nonempty from ⟨2,two⟩)
          omega
        have mul := Nat.mul_le_mul_left k (show (extra q).card+1≤2*q.primeFactors.card by omega)
        rw [Nat.mul_add,Nat.mul_one] at mul
        omega
      rw [ite_eq_left even]
      omega
    rw [ite_eq_right even]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty] at size
    have := Nat.mul_le_mul_left k size
    simp only [add_zero,mul_one] at this
    by_cases two : 2≤q.primeFactors.card
    · rw [ite_eq_left two]; omega
    have empty : missing q=∅ := Finset.eq_empty_of_forall_notMem (fun S hs =>
      two (missing_composite gp qg (Finset.mem_filter.mp hs).2))
    rw [show block q=∅ by unfold block; rw [empty,Finset.not_nonempty_iff_eq_empty.mp ne,Finset.empty_union],
      Finset.card_empty,Nat.mul_zero]
    exact Nat.zero_le _

theorem trace_mass (k : ℕ) (kp : 2≤k) {N g : ℕ} {A : Finset (Finset ℤ)} {x y : ℤ} {W : Finset ℤ}
    (legal : Legal (Ground N) A) (gap : y-x=(g:ℤ)) (gp : 0<g)
    (left : ∀ S∈A,x∈S∩W) (right : ∀ S∈A,y∈S∩W)
    (same : ∀ S∈A,∀ T∈A,S≠T → S∩T⊆W)
    (shared : ∀ S∈A,∀ z∈S∩W,∃ T∈A,S≠T ∧ z∈T) :
    k*(A.filter fun S => ¬IsAP (S∩W)).card≤W.card+bill k g := by
  classical
  let C := A.filter fun S => ¬IsAP (S∩W)
  let D := C.image fun S => S∩W
  have sub : C⊆A := Finset.filter_subset _ _
  have pair (S) (hs : S∈C) (T) (ht : T∈C) (ne : S≠T) : IsAP ((S∩W)∩(T∩W)) := by
    have inc := same S (sub hs) T (sub ht) ne
    have eq : (S∩W)∩(T∩W)=S∩T := by
      ext t
      simp only [Finset.mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2.1⟩,fun h =>
        have hw := inc (Finset.mem_inter.mpr h)
        ⟨⟨h.1,hw⟩,h.2,hw⟩⟩
    rw [eq]
    exact legal.2 S (sub hs) T (sub ht) ne
  have card : D.card=C.card := by
    apply Finset.card_image_of_injOn
    intro S hs T ht eq
    by_contra ne
    have ap := pair S hs T ht ne
    change S∩W=T∩W at eq
    rw [←eq,Finset.inter_self] at ap
    exact (Finset.mem_filter.mp hs).2 ap
  have data (P) (hp : P∈D) : x∈P ∧ y∈P ∧ ¬IsAP P := by
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨left S (sub hs),right S (sub hs),(Finset.mem_filter.mp hs).2⟩
  change k*C.card≤_
  rw [←card]
  have law (P) (hp : P∈D) (Q) (hq : Q∈D) (ne : P≠Q) : IsAP (P∩Q) := by
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hq
    exact pair S hs T ht (by rintro rfl; exact ne rfl)
  have supp (P) (hp : P∈D) : P⊆W := by
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.inter_subset_right
  apply occupied k kp gap gp supp (fun S hs => (data S hs).1)
    (fun S hs => (data S hs).2.1) (fun S hs => (data S hs).2.2)
  · exact law
  intro P hp z hz
  obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨T,ht,ne,tz⟩ := shared S (sub hs) z hz
  have xy (i : ℤ) (h : ∀ U∈A,i∈U∩W) : i∈S∩T :=
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (h S (sub hs))).1,(Finset.mem_inter.mp (h T ht)).1⟩
  have hx := xy x left
  have hy := xy y right
  have hit := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,tz⟩
  have inc : S∩T⊆S∩W := Finset.subset_inter Finset.inter_subset_left (same S (sub hs) T ht ne)
  obtain ⟨_,_,rep⟩ := actual_step (legal.2 S (sub hs) T ht ne)
  have div := apAt_dvd_sub rep hx hy
  rw [gap] at div
  exact ⟨Step (S∩T),⟨by exact_mod_cast div,fun w l u m => inc (fill rep hx hy w l u m)⟩,
    apAt_dvd_sub rep hx hit,fun w l u m => inc (fill rep hx hit w l u m)⟩

#print axioms trace_mass
end
end JSP233.DescentTrace
