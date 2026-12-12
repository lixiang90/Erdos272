module

public import Erdos272.Counting.APCount41
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section
namespace JSP233.EdgeWindow
open StarCompletion APGeometry APCount41
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- Fill the step-d lattice from x up to z, in either direction. -/
def Reach (x z : ℤ) (d : ℕ) (S : Finset ℤ) : Prop :=
  ∀ w : ℤ, min x z ≤ w → w ≤ max x z → (d:ℤ)∣w-x → w∈S

def Contains (x y : ℤ) (g : ℕ) (S : Finset ℤ) (d : ℕ) : Prop :=
  d∣g ∧ Reach x y d S

def Missing (x y : ℤ) (g : ℕ) (S : Finset ℤ) (h : ℕ) : Prop :=
  ¬Reach x y h S ∧ ∃ d e, Contains x y g S d ∧ Contains x y g S e ∧ Nat.gcd d e=h

/-- The finer step t/p is present between the anchors but fails on
one side, while the coarser step t reaches the specified point. -/
def Break (x y : ℤ) (S : Finset ℤ) (t p : ℕ) (right : Bool) : Prop :=
  Reach x y (t/p) S ∧ ∃ z, decide (x≤z)=right ∧ (t:ℤ)∣z-x ∧ Reach x z t S ∧ ¬Reach x z (t/p) S

theorem Reach.mono {x z : ℤ} {d e : ℕ} {S : Finset ℤ} (h : Reach x z d S) (de : d∣e) :
    Reach x z e S := fun w l u m => h w l u (dvd_trans (by exact_mod_cast de : (d:ℤ)∣e) m)

theorem fill {x z p : ℤ} {d : ℕ} {S : Finset ℤ}
    (ap : APAt (d:ℤ) p S) (hx : x∈S) (hz : z∈S) : Reach x z d S := by
  obtain ⟨_,l,r,f⟩ := apAt_rebase ap hx
  have xl := (f x).mp hx
  have zl := (f z).mp hz
  intro w lo hi div
  exact (f w).mpr ⟨by omega,by omega,div⟩

theorem step_dvd {x y p : ℤ} {g d t : ℕ} {S : Finset ℤ}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (ap : APAt (t:ℤ) p S) (hx : x∈S)
    (dg : d∣g) (reach : Reach x y d S) : t∣d := by
  have small := Nat.le_of_dvd gp dg
  have pt : x+(d:ℤ)∈S := reach _ (by omega) (by omega) (by simp)
  have h := apAt_dvd_sub ap hx pt
  rw [add_sub_cancel_left] at h
  exact_mod_cast h

/-- A step witnessed as a missing gcd cannot be witnessed twice.
This is distributivity in the divisor lattice, coordinate by coordinate. -/
theorem unique_missing {x y : ℤ} {g h : ℕ} {S T : Finset ℤ}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (hx : x∈S∩T) (hy : y∈S∩T)
    (a : Missing x y g S h) (b : Missing x y g T h) (ap : IsAP (S∩T)) : False := by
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
  have th : t∣h := by
    apply (Nat.factorization_le_iff_dvd tp.ne' (pos hp)).mp
    intro q
    have u := congrArg (fun n : ℕ => n.factorization q) de
    have v := congrArg (fun n : ℕ => n.factorization q) rs
    simp only [Nat.factorization_gcd (pos D.1) (pos E.1),Nat.factorization_gcd (pos R.1) (pos H.1),
      Finsupp.inf_apply] at u v
    change min (d.factorization q) (e.factorization q)=h.factorization q at u
    change min (r.factorization q) (s.factorization q)=h.factorization q at v
    change t.factorization q≤h.factorization q
    have dr := test D R q
    have ds := test D H q
    have er := test E R q
    have es := test E H q
    omega
  exact no (fun w l u m => (Finset.mem_inter.mp ((fill lattice hx hy).mono th w l u m)).1)

private theorem conflict {x y z w a : ℤ} {g t p : ℕ} {S T : Finset ℤ}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (hx : x∈S∩T) (ap : APAt (Step (S∩T):ℤ) a (S∩T))
    (tg : t∣g) (pt : p∣t) (common : Reach x y (t/p) (S∩T))
    (dz : (t:ℤ)∣z-x) (here : Reach x z t S) (there : Reach x w t T)
    (low : min x w≤z) (high : z≤max x w) (no : ¬Reach x z (t/p) S) : False := by
  have dt := step_dvd gap gp ap hx (dvd_trans (Nat.div_dvd_of_dvd pt) tg) common
  have hit : z∈S∩T := Finset.mem_inter.mpr ⟨here _ (by omega) (by omega) dz,there _ low high dz⟩
  exact no (fun i l u m => (Finset.mem_inter.mp ((fill ap hx hit).mono dt i l u m)).1)

theorem unique_break {x y : ℤ} {g t p : ℕ} {side : Bool} {S T : Finset ℤ}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (hx : x∈S∩T) (tg : t∣g) (pt : p∣t)
    (a : Break x y S t p side) (b : Break x y T t p side) (ap : IsAP (S∩T)) : False := by
  obtain ⟨a,z,sz,dz,rz,fz⟩ := a
  obtain ⟨b,w,sw,dw,rw',fw⟩ := b
  have same : x≤z ↔ x≤w := by simpa using (decide_eq_decide.mp (sz.trans sw.symm))
  by_cases h : min x w≤z ∧ z≤max x w
  · obtain ⟨_,_,rep⟩ := actual_step ap
    exact conflict gap gp hx rep tg pt (fun i l u m => Finset.mem_inter.mpr ⟨a i l u m,b i l u m⟩)
      dz rz rw' h.1 h.2 fz
  · rw [Finset.inter_comm] at ap hx
    obtain ⟨_,_,rep⟩ := actual_step ap
    exact conflict gap gp hx rep tg pt (fun i l u m => Finset.mem_inter.mpr ⟨b i l u m,a i l u m⟩)
      dw rw' rz (by omega) (by omega) fw

#print axioms unique_missing
#print axioms unique_break
end
end JSP233.EdgeWindow
