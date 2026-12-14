module

public import Erdos272.Core.N736.TwoMarksFactors
public import Mathlib.Data.Nat.Prime.Int

@[expose] public section
namespace JSP233.TwoMarksSieve
open StarCompletion APGeometry SourceBridge208 NearAP36 IntrinsicTriples208
open CoreNormal200000 ActualRun200000 CorePairHull200000
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {x y d p : ℤ} {S P : Finset ℤ}

structure Scale (d p x y : ℤ) where
  h : ℤ
  s : ℕ
  r : ℤ
  g : ℕ
  pos : 0 < h
  stride : 0 < s
  length : 0 < g
  step : d=h*s
  base : x-p=h*r
  dist : y-x=h*g
  reduced : ∀ q : ℕ, q.Prime → q∣g → q∣s → ¬(q:ℤ)∣r

private theorem prime_miss {q u : ℕ} {v : ℤ} (prime : q.Prime)
    (cop : Int.gcd (u:ℤ) v = 1) (div : q∣u) : ¬(q:ℤ) ∣ v := by
  intro h
  have b := Int.dvd_coe_gcd (Int.natCast_dvd_natCast.mpr div) h
  rw [cop,Nat.cast_one] at b
  exact prime.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp b))

theorem scale (hd : 0 < d) (xy : x < y) (p : ℤ) : Nonempty (Scale d p x y) := by
  obtain ⟨b⟩ := actual_normalization hd (x-p)
  obtain ⟨c⟩ := actual_normalization (show 0 < y-x by omega) b.g
  have pos : 0 < c.ell := by nlinarith only [b.g_pos,c.g_pos,c.point_eq]
  have eq : (c.ell.toNat:ℤ)=c.ell := Int.toNat_of_nonneg pos.le
  refine ⟨⟨c.g,c.ell.toNat*b.h,c.ell*b.ell,c.h,c.g_pos,
    Nat.mul_pos (by omega) b.h_pos,c.h_pos,?_,?_,?_,?_⟩⟩
  · rw [Nat.cast_mul,eq]
    exact b.step_eq.trans ((congrArg ((b.h:ℤ)*·) c.point_eq).trans (by ring))
  · exact b.point_eq.trans ((congrArg (b.ell*·) c.point_eq).trans (by ring))
  · exact c.step_eq.trans (mul_comm ..)
  intro q prime dv step r
  have nc := prime_miss prime c.coprime dv
  have dn : ¬q∣c.ell.toNat := fun z => nc (eq ▸ Int.natCast_dvd_natCast.mpr z)
  have db := (prime.dvd_mul.mp step).resolve_left dn
  exact prime_miss prime b.coprime db (((Nat.prime_iff_prime_int.mp prime).dvd_mul.mp r).resolve_left nc)

def divs (w : Scale d p x y) (i : ℕ) := Int.gcd (w.g:ℤ) (w.r-(w.s:ℤ)*i)

theorem Scale.offset (w : Scale d p x y) (i : ℕ) :
    x-(p+d*i) = w.h*(w.r-(w.s:ℤ)*i) := by
  nlinarith only [w.base,congrArg (fun z : ℤ => z*i) w.step]

theorem Scale.bad (w : Scale d p x y) {i : ℕ} (bad : divs w i ≠ 1) :
    ∃ q, Active w.g w.s q ∧ Hit w.r w.s q i := by
  let q := (divs w i).minFac
  have hp : q.Prime := Nat.minFac_prime bad
  have h : (q:ℤ)∣(divs w i:ℤ) := Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)
  have g := Int.natCast_dvd_natCast.mp (dvd_trans h (Int.gcd_dvd_left (w.g:ℤ) (w.r-(w.s:ℤ)*i)))
  have r := dvd_trans h (Int.gcd_dvd_right (w.g:ℤ) (w.r-(w.s:ℤ)*i))
  refine ⟨q,⟨hp,g,?_⟩,r⟩
  intro dv
  have both := dvd_add r (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr dv) (i:ℤ))
  exact w.reduced q hp g dv (by simpa only [sub_add_cancel] using both)

private theorem run_width {u v h : ℤ} (pos : 0 < h) (hx : x∈S)
    (hu : u∈Run S h x) (hv : v∈Run S h x) : v-u < h*MaxAPSize S := by
  let R := Run S h x
  have ne : R.Nonempty := ⟨u,hu⟩
  have l := R.min'_le u hu
  have t := R.le_max' v hv
  have e := apAt_span_eq (run_at pos hx) ne
  have m := mul_lt_mul_of_pos_left (show (R.card:ℤ)-1 < MaxAPSize S by
    have : R.card ≤ MaxAPSize S := run_card pos hx
    omega) pos
  change R.max' ne-R.min' ne=h*((R.card:ℤ)-1) at e
  omega

/-- Any AP cover can be replaced by its primitive hull and extended into
the single run based at x. -/
private theorem cover_run (xy : x < y) {z b : ℤ} (hz : z∈S)
    (eq : (Int.gcd (y-x) (x-z) : ℤ)=b)
    (cov : ∃ R : Finset ℤ, IsAP R ∧ ({z,x,y} : Finset ℤ) ⊆ R ∧ R ⊆ S) :
    z∈Run S b x ∧ y∈Run S b x := by
  have pos : 0 < b := by
    rw [←eq]
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (x-z) (by omega : y-x≠0)
  rw [show x-z=-(z-x) by omega,Int.gcd_neg] at eq
  obtain ⟨u,v⟩ := actual_cover_pair_in_run xy eq cov
  have sub := covers_subset_run (run_subset S b z) (apAt_rebase (run_at pos hz) u) u
  exact ⟨sub (run_mem pos hz),sub v⟩

theorem Scale.divides (w : Scale d p x y) (i : ℕ) : divs w i ∣ w.g :=
  Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (w.g:ℤ) (w.r-(w.s:ℤ)*i))

theorem Scale.cover (w : Scale d p x y) (xy : x < y) {i : ℕ} (hz : p+d*i∈S)
    (cov : ∃ R : Finset ℤ, IsAP R ∧ ({p+d*i,x,y} : Finset ℤ) ⊆ R ∧ R ⊆ S) :
    p+d*i∈Run S (w.h*divs w i) x ∧ y∈Run S (w.h*divs w i) x := by
  refine cover_run xy hz ?_ cov
  rw [w.dist,w.offset,Int.gcd_mul_left,Nat.cast_mul,Int.natCast_natAbs,abs_of_pos w.pos]
  rfl

theorem Scale.long (w : Scale d p x y) (xy : x < y) (hx : x∈S) (top : MaxAPSize S≤15)
    {i : ℕ} (hz : p+d*i∈S)
    (cov : ∃ R : Finset ℤ, IsAP R ∧ ({p+d*i,x,y} : Finset ℤ) ⊆ R ∧ R ⊆ S)
    (u v : ℕ) (hu : Active w.g w.s u) (hv : Active w.g w.s v) (ne : u≠v)
    (price : 15 ≤ u*v) (left : ¬Hit w.r w.s u i) (right : ¬Hit w.r w.s v i) : False := by
  let b := divs w i
  have hb : 0 < b := Int.gcd_pos_of_ne_zero_left _ (by have := w.length; omega : (w.g:ℤ) ≠ 0)
  have pos : 0 < w.h*b := mul_pos w.pos (by exact_mod_cast hb)
  have bound := run_width pos hx (run_mem pos hx) (w.cover xy hz cov).2
  rw [w.dist,mul_assoc] at bound
  have sm : w.g < b*MaxAPSize S := by
    exact_mod_cast (mul_lt_mul_iff_right₀ w.pos).mp bound
  obtain ⟨c,hc⟩ := w.divides i
  change w.g=b*c at hc
  rw [hc] at sm
  have small := (Nat.mul_lt_mul_left hb).mp sm
  have large : 0 < c := by
    by_contra! bad
    have g := w.length
    rw [show c=0 by omega,mul_zero] at hc
    omega
  have factor (q) (h : Active w.g w.s q) (avoid : ¬Hit w.r w.s q i) : q∣c := by
    have gd : q∣b*c := hc ▸ h.2.1
    apply (h.1.dvd_mul.mp gd).resolve_left
    exact fun div => avoid (dvd_trans (Int.natCast_dvd_natCast.mpr div) (Int.gcd_dvd_right (w.g:ℤ) (w.r-(w.s:ℤ)*i)))
  have dv := ((Nat.coprime_primes hu.1 hv.1).mpr ne).mul_dvd_of_dvd_of_dvd
    (factor u hu left) (factor v hv right)
  have := Nat.le_of_dvd large dv
  omega

def Touch (S : Finset ℤ) (w : Scale d p x y) (i : ℕ) :=
  divs w i=1 ∧ p+d*i∈Run S w.h x ∧ y∈Run S w.h x

theorem Scale.short (w : Scale d p x y) (hx : x∈S) :
    Short (MaxAPSize S) w.s (Touch S w) := by
  intro i j u v le
  have gap := run_width w.pos hx u.2.1 v.2.1
  have e : p+d*j-(p+d*i)=w.h*((↑(j-i : ℕ):ℤ)*w.s) := by
    rw [Nat.cast_sub le]
    nlinarith only [w.offset i,w.offset j]
  rw [e] at gap
  exact_mod_cast (mul_lt_mul_iff_right₀ w.pos).mp gap

private theorem Touch.avoid (w : Scale d p x y) {i q : ℕ}
    (h : Touch S w i) (prime : q.Prime) (div : q∣w.g) : ¬Hit w.r w.s q i :=
  prime_miss prime h.1 div

/-- Three exceptional points of a parity, four indices from first to last,
span twelve steps. With only thirteen points the two outside points must
lie between the extremes. The middle site would then have factor five. -/
theorem Scale.edge (w : Scale d p x y) (hx : x∈S) (a : MaxAPSize S=13)
    (s : w.s=3) (q : ℕ) (two : Active w.g w.s 2) (pq : Active w.g w.s q)
    (low : 5 ≤ q) (i : ℕ) (u : Touch S w i) (v : Touch S w (i+2))
    (z : Touch S w (i+4)) : False := by
  have dv := ((Nat.coprime_primes two.1 pq.1).mpr (by omega)).mul_dvd_of_dvd_of_dvd
    two.2.1 pq.2.1
  have lb := Nat.le_of_dvd w.length dv
  have left := run_width w.pos hx (run_mem w.pos hx) z.2.1
  have right := run_width w.pos hx u.2.1 u.2.2
  have L : p+d*↑(i+4 : ℕ)-x=w.h*(12-(w.r-(w.s:ℤ)*i)) := by
    have h := w.offset (i+4)
    rw [s] at h ⊢
    push_cast at h ⊢
    nlinarith only [h]
  have R : y-(p+d*i)=w.h*(w.g+(w.r-(w.s:ℤ)*i)) := by
    rw [mul_add,←w.offset,←w.dist]
    ring
  rw [L,a] at left
  rw [R,a] at right
  have l := (mul_lt_mul_iff_right₀ w.pos).mp left
  have r := (mul_lt_mul_iff_right₀ w.pos).mp right
  have miss := Touch.avoid w u two.1 two.2.1
  unfold Hit at miss
  norm_num at l r miss
  have val : w.r-(w.s:ℤ)*i=1 := by omega
  have mult := two.2.1
  have gg : w.g=10 := by omega
  apply Touch.avoid w v (by decide : Nat.Prime 5) (by rw [gg]; decide)
  unfold Hit
  rw [show w.r-(w.s:ℤ)*↑(i+2 : ℕ) = -5 by
    push_cast
    rw [s] at val ⊢
    norm_num at val ⊢
    omega]
  decide

end
end JSP233.TwoMarksSieve
