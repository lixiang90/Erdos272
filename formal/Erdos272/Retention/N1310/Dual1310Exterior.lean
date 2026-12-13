module

public import Erdos272.Retention.N1310.Dual1310Steps

@[expose] public section
namespace JSP233.Dual1310Window
open Dual1310Divisor (total)
set_option maxHeartbeats 1300000
open StarCompletion APGeometry APCount41 HarmonicAbel29
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- Adjoin the unused left endpoint c to the endpoint image before
counting residues. The resulting extra point cancels the rounding term. -/
private theorem rectangle {N c R d : ℕ} {F : Finset (Finset ℤ)}
    (cr : c<R) (pd : 0<d) (root : (c:ℤ)∈Ground N) (law : Legal (Ground N) F)
    (through : ∀ S∈F,(c:ℤ)∈S) (step : ∀ S∈F,∃ p,APAt (d:ℤ) p S)
    (ends : ∀ S∈F,Low S≠(c:ℤ) ∧ (R:ℤ)≤High S) :
    F.card≤(c/d)*((N-c)/d-(R-c-1)/d) := by
  let lo := fun S => (Low S).toNat
  let hi := fun S => (High S).toNat
  let A := F.image lo
  let B := F.image hi
  have ne (S) (hs : S∈F) : S.Nonempty := ⟨_,through S hs⟩
  have left (S) (hs : S∈F) : 1≤lo S ∧ lo S<c ∧ (lo S:ℤ)=Low S := by
    have a := (mem_ground N _).mp (law.1 S hs (low_spec (ne S hs)).1)
    have b := (low_spec (ne S hs)).2 _ (through S hs)
    have e := (ends S hs).1
    dsimp [lo]; omega
  have right (S) (hs : S∈F) : R≤hi S ∧ hi S≤N ∧ (hi S:ℤ)=High S := by
    have a := (mem_ground N _).mp (law.1 S hs (high_spec (ne S hs)).1)
    have e := (ends S hs).2
    dsimp [hi]; omega
  have ca : A.card≤c/d := by
    have count : (insert c A).card≤(c-1)/d+1 := by
      apply APExterior50.actual_residue_interval_card (a:=c) (u:=1) (v:=c)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl|m
        · have := (mem_ground N _).mp root
          exact Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
        obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp m
        exact Finset.mem_Icc.mpr ⟨(left S hs).1,(left S hs).2.1.le⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl|m
        · exact Nat.ModEq.refl _
        obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp m
        obtain ⟨_,p⟩ := step S hs
        apply Nat.modEq_of_dvd
        rw [(left S hs).2.2]
        exact apAt_dvd_sub p (through S hs) (low_spec (ne S hs)).1
    have absent : c∉A := by
      intro m
      obtain ⟨S,hs,eq⟩ := Finset.mem_image.mp m
      exact (left S hs).2.1.ne eq
    rw [Finset.card_insert_of_notMem absent] at count
    exact (Nat.le_of_succ_le_succ count).trans (Nat.div_le_div_right (Nat.sub_le c 1))
  have cb : B.card≤(N-c)/d-(R-c-1)/d := by
    let index (x : ℕ) := (x-c)/d
    have point (x : ℕ) (hx : x∈B) : R≤x ∧ x≤N ∧ index x*d=x-c := by
      obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨lo,up,h⟩ := right S hs
      obtain ⟨_,p⟩ := step S hs
      have dv : (d:ℤ) ∣ ((hi S-c:ℕ):ℤ) := by
        rw [Nat.cast_sub (by omega : c≤hi S),h]
        exact apAt_dvd_sub p (through S hs) (high_spec (ne S hs)).1
      exact ⟨lo,up,Nat.div_mul_cancel (by exact_mod_cast dv)⟩
    have into : Set.MapsTo index B (Finset.Ioc ((R-c-1)/d) ((N-c)/d)) := by
      intro x hx
      obtain ⟨rx,xn,eq⟩ := point x hx
      exact Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul pd).mpr (by omega),
        (Nat.le_div_iff_mul_le pd).mpr (by omega)⟩
    have inj : Set.InjOn index (↑B : Set ℕ) := by
      intro x hx y hy h
      have e := point x hx
      rw [h] at e
      have := point y hy
      omega
    simpa only [Nat.card_Ioc] using Finset.card_le_card_of_injOn index into inj
  let f (S) := (lo S,hi S)
  have into : Set.MapsTo f F (A.product B) := fun S hs =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem lo hs,Finset.mem_image_of_mem hi hs⟩
  have inj : Set.InjOn f (↑F : Set (Finset ℤ)) := by
    intro S hs T ht eq
    have l : lo S=lo T := congrArg Prod.fst eq
    have h : hi S=hi T := congrArg Prod.snd eq
    obtain ⟨_,p⟩ := step S hs
    obtain ⟨_,q⟩ := step T ht
    exact same_step_equal_of_endpoints (ne S hs) (ne T ht) p q
      (by rw [←(left S hs).2.2,←(left T ht).2.2,l])
      (by rw [←(right S hs).2.2,←(right T ht).2.2,h])
  exact (Finset.card_le_card_of_injOn f into inj).trans
    ((Finset.card_product A B).le.trans (Nat.mul_le_mul ca cb))

theorem exterior {N c R m : ℕ} {F : Finset (Finset ℤ)} {p : ℝ}
    (gap : p=0 ∨ (Saving m p ∧ ∀ S∈F, ¬2∣Step S))
    (root : (c:ℤ)∈Ground N) (cr : c<R) (rn : R≤N) (hi : N<1360) (law : Legal (Ground N) F)
    (ap : ∀ S∈F, IsAP S) (through : ∀ S∈F,(c:ℤ)∈S)
    (steps : ∀ S∈F,m+1≤Step S)
    (ends : ∀ S∈F,Low S≠(c:ℤ) ∧ (R:ℤ)≤High S) :
    (F.card:ℝ)+p*c*((N:ℝ)-R) ≤ c*(total m (N-c)-total m (R-c-1)+loss p) := by
  let a := R-c-1
  let b := N-c
  have len : (b:ℝ)-a-1=(N:ℝ)-R := by
    dsimp only [a,b]
    rw [Nat.cast_sub (cr.le.trans rn),Nat.cast_sub (by omega : 1≤R-c),Nat.cast_sub cr.le,Nat.cast_one]
    ring
  have maps : Set.MapsTo Step F (Finset.Icc (m+1) 1600) := by
    intro S hs
    obtain ⟨_,_,p⟩ := actual_step (ap S hs)
    have le := low_spec (isAP_nonempty (ap S hs))
    have gt := lt_of_le_of_ne (le.2 _ (through S hs)) (ends S hs).1
    have low := (mem_ground N _).mp (law.1 S hs le.1)
    have b := Int.le_of_dvd (sub_pos.mpr gt) (apAt_dvd_sub p le.1 (through S hs))
    exact Finset.mem_Icc.mpr ⟨steps S hs,by omega⟩
  have each (d : ℕ) (hd : d∈Finset.Icc (m+1) 1600) :
      ((F.filter (fun S => Step S=d)).card:ℝ)≤
      (c:ℝ)*((((N-c)/d:ℕ):ℝ)/d-(((R-c-1)/d:ℕ):ℝ)/d) := by
    have pd : 0<d := by have := (Finset.mem_Icc.mp hd).1; omega
    let G := F.filter (fun S => Step S=d)
    have sub : G⊆F := Finset.filter_subset _ _
    have card := rectangle (F:=G) (d:=d) cr pd root
      ⟨fun S hs => law.1 S (sub hs),fun S hs T ht => law.2 S (sub hs) T (sub ht)⟩
      (fun S hs => through S (sub hs)) (by
        intro S hs
        obtain ⟨_,p,h⟩ := actual_step (ap S (sub hs))
        exact ⟨p,by simpa only [(Finset.mem_filter.mp hs).2] using h⟩)
      (fun S hs => ends S (sub hs))
    have bound : (G.card:ℝ)≤((c/d:ℕ):ℝ)*(((N-c)/d-(R-c-1)/d:ℕ):ℝ) := by exact_mod_cast card
    have subd : (R-c-1)/d≤(N-c)/d := Nat.div_le_div_right (by omega)
    apply (bound.trans (mul_le_mul_of_nonneg_right (Nat.cast_div_le (α:=ℝ) (m:=c) (n:=d))
      (Nat.cast_nonneg _))).trans
    rw [Nat.cast_sub subd]
    exact le_of_eq (by ring)
  let I := Finset.Icc (m+1) 1600
  have price : (∑ d∈I, (c:ℝ)*delta a b d)=c*(total m b-total m a) := by
    rw [←Finset.mul_sum]
    simp only [total,delta,Finset.sum_sub_distrib,I]
  change ∀ d∈I, ((F.filter fun S => Step S=d).card:ℝ)≤c*delta a b d at each
  by_cases zero : p=0
  · have h := Finset.sum_le_sum each
    rw [←Nat.cast_sum,←Finset.card_eq_sum_card_fiberwise maps,price] at h
    simpa [zero,loss] using h
  obtain ⟨⟨D,good,saving,tax⟩,no⟩ := gap.resolve_left zero
  have inc : D⊆I := fun d hd => Finset.mem_Icc.mpr (by have := good d hd; omega)
  have paid (d : ℕ) (hd : d∈I) :
      ((F.filter fun S => Step S=d).card:ℝ)+(if d∈D then (c:ℝ)*delta a b d else 0)≤c*delta a b d := by
    split
    · next inside =>
      have empty : F.filter (fun S => Step S=d)=∅ := Finset.eq_empty_of_forall_notMem (by
        intro S hs
        obtain ⟨mem,st⟩ := Finset.mem_filter.mp hs
        exact no S mem (st.symm ▸ (good d inside).2.2))
      simp [empty]
    simpa using each d hd
  have sum := Finset.sum_le_sum paid
  have eq : I.filter (fun d => d∈D)=D := by
    ext d; simp only [Finset.mem_filter]; exact and_iff_right_of_imp (fun hd => inc hd)
  rw [Finset.sum_add_distrib,←Finset.sum_filter,eq,←Finset.mul_sum,←Nat.cast_sum,
    ←Finset.card_eq_sum_card_fiberwise maps,price] at sum
  have diff := Finset.sum_le_sum (s:=D) (fun d hd =>
    (abs_le.mp (floors (a:=a) (b:=b) (show 0<d by have := good d hd;omega))).1)
  rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,←Finset.mul_sum,len] at diff
  have sn := mul_le_mul_of_nonneg_left saving (sub_nonneg.mpr (show (R:ℝ)≤N by exact_mod_cast rn))
  have gain : p*((N:ℝ)-R)≤(∑ d∈D,delta a b d)+loss p := by
    rw [loss,ite_eq_right zero]
    linarith only [diff,sn,tax]
  change _ ≤ c*(total m b-total m a+loss p)
  linarith only [sum,mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg (α:=ℝ) c)]

#print axioms exterior
end
end JSP233.Dual1310Window
