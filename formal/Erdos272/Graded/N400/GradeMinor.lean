module

public import Erdos272.Graded.N400.GradeTight
import all Erdos272.Core.N736.TwoMarksTriples

@[expose] public section
namespace JSP233.GradeMinor
open StarCompletion APGeometry SourceBridge208 NearAP36 IntrinsicTriples208
open ActualRun200000 CorePairHull200000 IndexedCorePairs200000
open TwoMarksSieve PrimePairResidue200000
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {x y d p : ℤ} {S P : Finset ℤ}

/-- A run meeting the core has at most one core point every s sites.
With four exterior points it is too short for two active primes. -/
private theorem narrow (w : Scale d p x y) (hx : x∈S) (ap : APAt d p P)
    (few : (S\P).card≤4) (two : Active w.g w.s 2) {q : ℕ} (odd : Active w.g w.s q)
    (large : 3≤q) (step : 3≤w.s) (touch : y∈Run S w.h x) : False := by
  obtain ⟨lim,metric,_⟩ := run_bound w hx ap few (by omega)
  have length := metric x (run_mem w.pos hx) y touch
  rw [w.dist] at length
  have := (mul_le_mul_iff_right₀ w.pos).mp length
  have twice : 2*q≤w.g :=
    Nat.le_of_dvd w.length (((Nat.coprime_primes two.1 odd.1).mpr (by omega)).mul_dvd_of_dvd_of_dvd
      two.2.1 odd.2.1)
  have off : q≠w.s := fun e => odd.2.2 (dvd_of_eq e)
  split_ifs at lim <;> omega

/-- For a fixed pair of marks, count the core points that force a
triple not contained in any arithmetic progression in S. -/
theorem coupled (hd : 0<d) (hp : MaximalAPCore S P) (atP : APAt d p P)
    (grid : P=(Finset.range (MaxAPSize S)).image (fun i : ℕ => p+d*i))
    (lo : 9≤MaxAPSize S) (few : (S\P).card≤4) (hi : MaxAPSize S≤15)
    (xy : x<y) (ex : x∈S \ P) (ey : y∈S \ P) : pairs (MaxAPSize S)≤(Joined S P {x,y}).card := by
  obtain ⟨hx,xp⟩ := Finset.mem_sdiff.mp ex
  obtain ⟨hy,yp⟩ := Finset.mem_sdiff.mp ey
  obtain ⟨w⟩ := scale hd xy p
  let U (i : ℕ) := ({p+d*i,x,y} : Finset ℤ)∈Pool S
  have inside (i : ℕ) (b : i<MaxAPSize S) : p+d*i∈P :=
    by rw [grid]; exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr b,rfl⟩
  have cov (i : ℕ) (b : i<MaxAPSize S) (no : ¬U i) :
      ∃ R : Finset ℤ, IsAP R ∧ ({p+d*i,x,y} : Finset ℤ) ⊆ R ∧ R ⊆ S := by
    by_contra miss
    have z := inside i b
    have xz : p+d*i≠x := fun e => xp (e ▸ z)
    have yz : p+d*i≠y := fun e => yp (e ▸ z)
    exact no (mem_pool.mpr ⟨Finset.insert_subset_iff.mpr ⟨hp.1 z,
      Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩⟩,
      by simp [xz,yz,xy.ne],miss⟩)
  let T (i : ℕ) := Touch S w i ∧ i<MaxAPSize S
  have empty (one : w.s=1) (i) (u : T i) : False := by
    have e : d=w.h := w.step.trans (by rw [one,Nat.cast_one,mul_one])
    have h : p+d*i∈Run S d x := by
      have r := u.1.2.1
      rwa [←e] at r
    exact Finset.disjoint_left.mp (same_step_run_disjoint_core hp atP ex) (inside _ u.2) h
  have gap (i j) (ti : T i) (tj : T j) (le : i≤j) :
      j-i≤ if w.s=2 then 4 else 2 := by
    by_cases unit : w.s=1
    · exact False.elim (empty unit i ti)
    have := w.stride
    obtain ⟨lim,metric,_⟩ := run_bound w hx atP few (by omega)
    have width := metric _ ti.1.2.1 _ tj.1.2.1
    rw [show p+d*j-(p+d*i)=w.h*((↑(j-i : ℕ):ℤ)*w.s) by
      rw [Nat.cast_sub le];nlinarith only [w.offset i,w.offset j]] at width
    have upper := (mul_le_mul_iff_right₀ w.pos).mp width
    split
    next eq => rw [eq,Nat.cast_ofNat] at upper; rw [ite_eq_left eq] at lim;omega
    next eq =>
      rw [ite_eq_right eq] at lim
      have := mul_le_mul_of_nonneg_left (show (3:ℤ)≤w.s by omega)
        (show 0≤(↑(j-i : ℕ):ℤ) by omega)
      split_ifs at lim <;> omega
  let _ : DecidablePred U := fun i => Classical.propDecidable (U i)
  let V := (Finset.range (MaxAPSize S)).filter U
  have num : pairs (MaxAPSize S)≤V.card := by
    refine enough (U:=U) (r:=w.r) (g:=w.g) lo gap ?_ w.stride empty ?_ ?_ ?_
    · intro two len i j ti tj d4
      rw [len]
      refine tight w two atP few ex ey (inside i ti.2) (inside j tj.2) ti.1 tj.1 d4
        (fun t lt => inside _ (by omega)) ?_
      exact fun t lt no => (w.cover xy (hp.1 (inside t (by omega))) (cov t (by omega) no)).1
    · exact fun ev q odd low s i t => narrow w hx atP few ev odd low s t.1.2.2
    · intro i b ht no
      apply w.bad
      intro gcd
      have run := w.cover xy (hp.1 (inside i b)) (cov i b no)
      rw [gcd,Nat.cast_one,mul_one] at run
      exact ht ⟨⟨gcd,run⟩,b⟩
    · intro i b q r hq hr ne price u v
      by_contra no
      exact w.long xy hx hi (hp.1 (inside i b)) (cov i b no) q r hq hr ne price u v
  refine num.trans (Finset.card_le_card_of_injOn (fun i : ℕ => ({p+d*i,x,y} : Finset ℤ)) ?_ ?_)
  · intro i h
    obtain ⟨b,m⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨m,recover (Finset.insert_subset_iff.mpr
      ⟨ex,Finset.singleton_subset_iff.mpr ey⟩) (inside _ (Finset.mem_range.mp b))⟩
  intro i hi j _ eq
  dsimp only at eq
  have inP := inside i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  have inj := point_injective (p:=p) hd
  have m : p+d*i∈({p+d*j,x,y} : Finset ℤ) := eq ▸ Finset.mem_insert_self _ _
  simp only [Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with e|e|e
  · exact inj e
  · exact False.elim (xp (e ▸ inP))
  · exact False.elim (yp (e ▸ inP))

end
end JSP233.GradeMinor
