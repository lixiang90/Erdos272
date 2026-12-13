module

public import Erdos272.Counting.N1200.DescentExterior

@[expose] public section
namespace JSP233.ChainTrace
open StarCompletion APGeometry APCount41 EdgeWindow SourceBridge208
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- All gaps on a chain of steps h,2h,4h,... have the same label.
A progression in the intersection would fill the coarser missing step. -/
def Fault (x y : ℤ) (g : ℕ) (S : Finset ℤ) (h : ℕ) : Prop :=
  ¬2∣h ∧ ∃ k : ℕ, Missing x y g S (2^k*h)

private theorem comparable {x y : ℤ} {g h k : ℕ} {S T : Finset ℤ}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (hx : x∈S∩T) (hy : y∈S∩T)
    (a : Missing x y g S h) (b : Missing x y g T k) (kh : k∣h) (ap : IsAP (S∩T)) : False := by
  obtain ⟨no,d,e,D,E,de⟩ := a
  obtain ⟨_,r,s,R,H,rs⟩ := b
  obtain ⟨tp,p,lattice⟩ := actual_step ap
  let t := Step (S∩T)
  have test {i j : ℕ} (hi : Contains x y g S i) (hj : Contains x y g T j) (q : ℕ) :
      t.factorization q ≤ max (i.factorization q) (j.factorization q) := by
    have ip := Nat.pos_of_dvd_of_pos hi.1 gp
    have jp := Nat.pos_of_dvd_of_pos hj.1 gp
    have div : t∣Nat.lcm i j := by
      apply step_dvd gap gp lattice hx (Nat.lcm_dvd hi.1 hj.1)
      intro w l u m
      exact Finset.mem_inter.mpr ⟨hi.2.mono (Nat.dvd_lcm_left i j) w l u m,
        hj.2.mono (Nat.dvd_lcm_right i j) w l u m⟩
    have le := (Nat.factorization_le_iff_dvd tp.ne' (Nat.lcm_pos ip jp).ne').mpr div
    rw [Nat.factorization_lcm ip.ne' jp.ne'] at le
    exact le q
  have pos {i : ℕ} (m : i∣g) := (Nat.pos_of_dvd_of_pos m gp).ne'
  have hp : h∣g := de ▸ dvd_trans (Nat.gcd_dvd_left d e) D.1
  have kp : k∣g := rs ▸ dvd_trans (Nat.gcd_dvd_left r s) R.1
  have fk := (Nat.factorization_le_iff_dvd (pos kp) (pos hp)).mpr kh
  have th : t∣h := by
    apply (Nat.factorization_le_iff_dvd tp.ne' (pos hp)).mp
    intro q
    have u := congrArg (fun n : ℕ => n.factorization q) de
    have v := congrArg (fun n : ℕ => n.factorization q) rs
    simp only [Nat.factorization_gcd (pos D.1) (pos E.1),Nat.factorization_gcd (pos R.1) (pos H.1),
      Finsupp.inf_apply] at u v
    change min (d.factorization q) (e.factorization q)=h.factorization q at u
    change min (r.factorization q) (s.factorization q)=k.factorization q at v
    have le : k.factorization q≤h.factorization q := fk q
    change t.factorization q≤h.factorization q
    have dr := test D R q
    have ds := test D H q
    have er := test E R q
    have es := test E H q
    omega
  exact no (fun w l u m => (Finset.mem_inter.mp ((fill lattice hx hy).mono th w l u m)).1)

theorem incompatible {x y : ℤ} {S T : Finset ℤ} {g h : ℕ}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (hx : x∈S∩T) (hy : y∈S∩T)
    (fault : Fault x y g S h) (full : Reach x y h T) (ap : IsAP (S∩T)) : False := by
  obtain ⟨k,absent⟩ := fault.2
  have full := full.mono (dvd_mul_left h (2^k) : h∣2^k*h)
  obtain ⟨no,d,e,D,E,de⟩ := absent
  rw [←de] at full no
  obtain ⟨_,_,lattice⟩ := actual_step ap
  have div {u : ℕ} (inc : Contains x y g S u) (du : Nat.gcd d e∣u) : Step (S∩T)∣u := by
    apply step_dvd gap gp lattice hx inc.1
    intro w l r m
    exact Finset.mem_inter.mpr ⟨inc.2 w l r m,full.mono du w l r m⟩
  have step := Nat.dvd_gcd (div D (Nat.gcd_dvd_left d e)) (div E (Nat.gcd_dvd_right d e))
  apply no
  intro w l r m
  exact (Finset.mem_inter.mp ((fill lattice hx hy).mono step w l r m)).1


theorem unique_fault {x y : ℤ} {g h : ℕ} {S T : Finset ℤ}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (hx : x∈S∩T) (hy : y∈S∩T)
    (a : Fault x y g S h) (b : Fault x y g T h) (ap : IsAP (S∩T)) : False := by
  obtain ⟨i,hi⟩ := a.2
  obtain ⟨j,hj⟩ := b.2
  rcases le_total j i with m|m
  · exact comparable gap gp hx hy hi hj (Nat.mul_dvd_mul_right (pow_dvd_pow 2 m) h) ap
  rw [Finset.inter_comm] at hx hy ap
  exact comparable gap gp hx hy hj hi (Nat.mul_dvd_mul_right (pow_dvd_pow 2 m) h) ap

theorem composite {x y : ℤ} {S : Finset ℤ} {g q : ℕ} (gp : 0<g) (qg : q∣g)
    (fault : Fault x y g S (g/q)) : 2≤q.primeFactors.card := by
  obtain ⟨k,no,d,e,D,E,de⟩ := fault.2
  let h := g/q
  have hp := Nat.div_pos (Nat.le_of_dvd gp qg) (Nat.pos_of_dvd_of_pos qg gp)
  have dv : 2^k*h∣g := dvd_trans (show 2^k*h∣d by rw [←show d.gcd e=2^k*h from de];exact Nat.gcd_dvd_left d e) D.1
  have qp := (Nat.pos_of_dvd_of_pos qg gp).ne'
  have kp : 0<2^k*h := Nat.pos_of_dvd_of_pos dv gp
  obtain ⟨a,ha⟩ := dv
  have pos : 0<a := by rw [ha] at gp;exact Nat.pos_of_mul_pos_left gp
  have eq : g/a=2^k*h := by rw [ha,Nat.mul_div_cancel _ pos]
  have many := DescentTrace.missing_composite (x:=x) (y:=y) (S:=S) gp
    (show a∣g by rw [ha];exact dvd_mul_left _ _) (by rw [eq]; exact ⟨no,d,e,D,E,de⟩)
  have ad : a∣q := by
    apply Nat.dvd_of_mul_dvd_mul_left hp
    rw [Nat.div_mul_cancel qg]
    have dg : h*a∣(2^k*h)*a := Nat.mul_dvd_mul_right (dvd_mul_left _ _) a
    exact dg.trans (dvd_of_eq ha.symm)
  apply many.trans
  exact Finset.card_le_card (Nat.primeFactors_mono ad qp)

#print axioms unique_fault
#print axioms composite
end
end JSP233.ChainTrace
