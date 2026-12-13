module

public import Erdos272.Arithmetic.N1600.SpikeWeight
public import Erdos272.Counting.N4500.PrimitiveSites
public import Erdos272.Counting.N5000.EdgePair

@[expose] public section
namespace JSP233.SpikePair
open SpikeWeight (price base extra peaks uniform)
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
theorem occupied (k : ℕ) {g : ℕ} {x y : ℤ} {A : Finset (Finset ℤ)} {W : Finset ℤ}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (sub : ∀ S∈A,S⊆W)
    (left : ∀ S∈A,x∈S) (right : ∀ S∈A,y∈S) (bad : ∀ S∈A,¬IsAP S)
    (pair : ∀ S∈A,∀ T∈A,S≠T → IsAP (S∩T))
    (seen : ∀ S∈A,∀ z∈S,∃ d, Contains x y g S d ∧ (d:ℤ)∣z-x ∧ Reach x z d S) :
    k*A.card≤W.card+total g (price k) := by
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
  apply le_trans _ (Nat.add_le_add_right (disjoint_sites gp x W) (total g (price k)))
  unfold total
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
  have high : (extra q).card≤2*q.primeFactors.card := by
    apply Finset.card_biUnion_le.trans
    rw [Nat.mul_comm 2,←smul_eq_mul,←Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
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
    exact (Finset.card_union_le ..).trans (Nat.add_le_add (one true) (one false))
  unfold price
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
    have pts := paid_sites gap gp qg (fun w l u m => sub S full.1 (full.2 w l u m))
    change k*(missing q ∪ extra q).card ≤ _
    rw [none,Finset.empty_union]
    have := Nat.mul_le_mul_left k high
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty] at size
    have := Nat.mul_le_mul_left k size
    simp only [add_zero,mul_one] at this
    omega

theorem trace_mass (k : ℕ) {N g : ℕ} {A : Finset (Finset ℤ)} {x y : ℤ} {W : Finset ℤ}
    (legal : Legal (Ground N) A) (gap : y-x=(g:ℤ)) (gp : 0<g)
    (left : ∀ S∈A,x∈S∩W) (right : ∀ S∈A,y∈S∩W)
    (same : ∀ S∈A,∀ T∈A,S≠T → S∩T⊆W)
    (shared : ∀ S∈A,∀ z∈S∩W,∃ T∈A,S≠T ∧ z∈T) :
    k*(A.filter fun S => ¬IsAP (S∩W)).card≤W.card+total g (price k) := by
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
  apply occupied k gap gp supp (fun S hs => (data S hs).1)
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

theorem pair_mass {N k : ℕ} {A : Finset (Finset ℤ)} {x y : ℤ}
    (legal : Legal (Ground N) A) (xy : x<y) (left : ∀ S∈A,x∈S) (right : ∀ S∈A,y∈S)
    (small : N≤1700) : (∑ S∈A,min k (Defect S))≤N+base k+extra (y-x).toNat (peaks k) := by
  classical
  by_cases low : k=5 ∨ k=6
  swap
  · have h := ExclusiveWindow.pair_mass (k:=k) legal xy left right (by omega)
    simpa [base,peaks,extra,show k≠5 by omega,show k≠6 by omega] using h
  by_cases nonempty : A.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]
  obtain ⟨P,hP⟩ := nonempty
  have hx := (mem_ground N x).mp (legal.1 P hP (left P hP))
  have hy := (mem_ground N y).mp (legal.1 P hP (right P hP))
  let g := (y-x).toNat
  have gap : y-x=(g:ℤ) := by unfold g; omega
  have gp : 0<g := by omega
  by_cases two : 1<A.card
  swap
  · have h := Finset.sum_le_sum (s:=A) (fun S _ => min_le_left k (Defect S))
    rw [Finset.sum_const,smul_eq_mul] at h
    have t := Nat.mul_le_mul_right k (show A.card≤1 by omega)
    rcases low with rfl|rfl <;> norm_num [base] <;> omega
  let W := (Ground N).filter fun z => ∃ S∈A,∃ T∈A,S≠T ∧ z∈S∩T
  have inside : W⊆Ground N := Finset.filter_subset _ _
  have same (S) (hs : S∈A) (T) (ht : T∈A) (ne : S≠T) : S∩T⊆W := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨legal.1 S hs (Finset.mem_inter.mp hz).1,S,hs,T,ht,ne,hz⟩
  have anchor (i : ℤ) (h : ∀ S∈A,i∈S) (S) (hs : S∈A) : i∈S∩W := by
    obtain ⟨T,ht,ne⟩ := Finset.exists_mem_ne two S
    exact Finset.mem_inter.mpr ⟨h S hs,same S hs T ht ne.symm (Finset.mem_inter.mpr ⟨h S hs,h T ht⟩)⟩
  have shared (S) (_ : S∈A) (z) (hz : z∈S∩W) : ∃ T∈A,S≠T ∧ z∈T := by
    obtain ⟨T,ht,U,hu,ne,h⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
    by_cases eq : S=T
    · exact ⟨U,hu,by rw [eq]; exact ne,(Finset.mem_inter.mp h).2⟩
    exact ⟨T,ht,eq,(Finset.mem_inter.mp h).1⟩
  have disj : Set.Pairwise (↑A) (fun S T => Disjoint (S\W) (T\W)) := by
    intro S hs T ht ne
    apply Finset.disjoint_left.mpr
    intro z hS hT
    exact (Finset.mem_sdiff.mp hS).2 (same S hs T ht ne
      (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hS).1,(Finset.mem_sdiff.mp hT).1⟩))
  have outside : (∑ S∈A,(S\W).card)+W.card≤N := by
    have sub : A.biUnion (fun S => S\W)⊆Ground N\W := by
      intro z hz
      obtain ⟨S,hs,h⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_sdiff.mpr ⟨legal.1 S hs (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩
    rw [←Finset.card_biUnion disj]
    exact (Nat.add_le_add_right (Finset.card_le_card sub) _).trans_eq
      ((Finset.card_sdiff_add_card_eq_card inside).trans (ground_card N))
  have point (S) (_ : S∈A) :
      min k (Defect S)≤(S\W).card+(if ¬IsAP (S∩W) then k else 0) := by
    by_cases h : IsAP (S∩W)
    · have := AP_card_le_max h Finset.inter_subset_left
      have eq := Finset.card_sdiff_add_card_inter S W
      unfold Defect
      omega
    · rw [ite_eq_left h]; omega
  have cost := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,smul_eq_mul] at cost
  have trace := trace_mass k legal gap gp (anchor x left) (anchor y right) same shared
  have code := uniform low gp (by omega)
  rw [Nat.mul_comm _ k] at cost
  change _ ≤ N+base k+extra g (peaks k)
  omega

#print axioms pair_mass
end
end JSP233.SpikePair
