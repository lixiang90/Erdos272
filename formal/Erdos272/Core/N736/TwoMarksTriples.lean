module

public import Erdos272.Core.N736.TwoMarksGeometry

@[expose] public section
namespace JSP233.TwoMarksSieve
open StarCompletion APGeometry SourceBridge208 NearAP36 IntrinsicTriples208
open ActualRun200000 CorePairHull200000 IndexedCorePairs200000
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {x y d p : ℤ} {S P : Finset ℤ}

def Joined (S P A : Finset ℤ) : Finset (Finset ℤ) :=
  (Pool S).filter (fun R => R \ P=A)

private theorem recover {A : Finset ℤ} (h : A ⊆ S \ P) {z : ℤ} (hz : z∈P) :
    insert z A \ P=A := by
  ext w
  simp only [Finset.mem_sdiff, Finset.mem_insert]
  constructor
  · rintro ⟨rfl|m,avoid⟩
    · exact (avoid hz).elim
    exact m
  exact fun m => ⟨.inr m,(Finset.mem_sdiff.mp (h m)).2⟩

/-- For a fixed pair of marks at least two choices of the core point
force a triple not contained in any arithmetic progression in S. -/
theorem joined (hd : 0<d) (hp : MaximalAPCore S P) (atP : APAt d p P)
    (grid : P=(Finset.range (MaxAPSize S)).image (fun i : ℕ => p+d*i))
    (lo : 12≤MaxAPSize S) (hi : MaxAPSize S≤15)
    (xy : x<y) (ex : x∈S \ P) (ey : y∈S \ P) : 2≤(Joined S P {x,y}).card := by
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
  have gap : Short (MaxAPSize S) w.s T :=
    fun i j t u ij => w.short hx i j t.1 u.1 ij
  have empty (one : w.s=1) (i) (u : T i) : False := by
    have e : d=w.h := w.step.trans (by rw [one,Nat.cast_one,mul_one])
    have h : p+d*i∈Run S d x := by
      have r := u.1.2.1
      rwa [←e] at r
    exact Finset.disjoint_left.mp (same_step_run_disjoint_core hp atP ex) (inside _ u.2) h
  let _ : DecidablePred U := fun i => Classical.propDecidable (U i)
  let V := (Finset.range (MaxAPSize S)).filter U
  have num : 2≤V.card := by
    refine indices (U:=U) (r:=w.r) (g:=w.g) lo hi w.stride gap empty ?_ ?_ ?_
    · exact fun a s q even prime low i t u v => w.edge hx a s q even prime low i t.1 u.1 v.1
    · intro i b ht no
      apply w.bad
      intro gcd
      have run := w.cover xy (hp.1 (inside i b)) (cov i b no)
      rw [gcd,Nat.cast_one,mul_one] at run
      exact ht ⟨⟨gcd,run⟩,b⟩
    · intro i b q r hq hr ne price u v
      by_contra no
      exact w.long xy hx hi (hp.1 (inside i b)) (cov i b no) q r hq hr ne price u v
  have hit (i : ℕ) (h : i∈V) :
      ({p+d*i,x,y} : Finset ℤ)∈Joined S P {x,y} := by
    obtain ⟨b,m⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨m,recover (Finset.insert_subset_iff.mpr
      ⟨ex,Finset.singleton_subset_iff.mpr ey⟩) (inside _ (Finset.mem_range.mp b))⟩
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp num
  refine Finset.one_lt_card.mpr ⟨_,hit i hi,_,hit j hj,?_⟩
  intro eq
  have inP := inside i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  have inj := point_injective (p:=p) hd
  have m : p+d*i∈({p+d*j,x,y} : Finset ℤ) := eq ▸ Finset.mem_insert_self _ _
  simp only [Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with e|e|e
  · exact ne (inj e)
  · exact xp (e ▸ inP)
  · exact yp (e ▸ inP)

#print axioms joined
end
end JSP233.TwoMarksSieve
