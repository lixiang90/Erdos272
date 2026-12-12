module

public import Erdos272.Counting.N18648.StrideBudget
public import Erdos272.Counting.APExterior50

@[expose] public section
namespace JSP233.DoubleWindow
open StarCompletion APGeometry SourceBridge208 FarCapacity112
open scoped Classical BigOperators
set_option autoImplicit false

/-- On a line of step d each of the two residues modulo 2d
contains at least half the points, rounded down. -/
private theorem half {P : Finset ℤ} {d t u : ℤ} (ap : APAt d t P)
    (ht : t∈P) (align : d∣u-t) :
    ∃ R⊆P, APAt (2*d) u R ∧ P.card/2≤R.card := by
  let R := P.filter (fun y => 2*d∣y-u)
  have step (y : ℤ) (hy : y∈P) : d∣y-u := by
    rw [show y-u=(y-t)-(u-t) by ring]
    exact dvd_sub (apAt_dvd_sub ap ht hy) align
  have line : APAt (2*d) u R := by
    obtain ⟨pos,l,r,h⟩ := ap
    refine ⟨by omega,l,r,fun z => ?_⟩
    change z∈R ↔ _
    rw [show z∈R ↔ z∈P ∧ 2*d∣z-u from Finset.mem_filter]
    refine ⟨fun hz => ⟨((h z).mp hz.1).1,((h z).mp hz.1).2.1,hz.2⟩,fun hz => ⟨?_,hz.2.2⟩⟩
    apply (h z).mpr
    refine ⟨hz.1,hz.2.1,?_⟩
    rw [show z-t=(z-u)+(u-t) by ring]
    exact dvd_add (dvd_trans (dvd_mul_left _ _) hz.2.2) align
  refine ⟨R,Finset.filter_subset _ _,line,?_⟩
  let A := P\R
  let m := P.min' ⟨_,ht⟩
  have mapped (z : ℤ) (hz : z∈A.erase m) : z-d∈R := by
    obtain ⟨ne,member⟩ := Finset.mem_erase.mp hz
    obtain ⟨mem,miss⟩ := Finset.mem_sdiff.mp member
    obtain ⟨i,hi⟩ := step z mem
    have p : z-u≠2*d*(i/2) := fun e => miss (Finset.mem_filter.mpr ⟨mem,_,e⟩)
    have odd : i=2*(i/2)+1 := by
      by_contra bad
      apply p
      have ev : i=2*(i/2) := by omega
      calc
        _ = d*i := hi
        _ = 2*d*(i/2) := by linear_combination d*ev
    have hm : m∈P := Finset.min'_mem P _
    have lt : m<z := lt_of_le_of_ne (Finset.min'_le _ _ mem) (Ne.symm ne)
    have gap := Int.le_of_dvd (sub_pos.mpr lt) (apAt_dvd_sub ap hm mem)
    have pos := ap.1
    refine Finset.mem_filter.mpr ⟨apAt_fill (z:=z-d) ap hm mem (by omega) (by omega) ?_,i/2,?_⟩
    · rw [show z-d-m=(z-m)-d by ring]
      exact dvd_sub (apAt_dvd_sub ap hm mem) (dvd_refl _)
    · linear_combination hi+d*odd
  have inj : Set.InjOn (fun z : ℤ => z-d) (A.erase m : Set ℤ) :=
    fun i _ j _ eq => by change i-d=j-d at eq; omega
  have size := Finset.card_le_card_of_injOn _ mapped inj
  have erase : A.card≤(A.erase m).card+1 := by rw [Finset.card_erase_eq_ite]; split <;> omega
  have sub : R⊆P := Finset.filter_subset _ _
  have diff : A.card=P.card-R.card := Finset.card_sdiff_of_subset sub
  omega

private theorem on_line {n d : ℕ} {u : ℤ} {A : Finset ℤ} (ug : u∈Ground n)
    (sub : A⊆Ground n) (line : ∀ z∈A,(d:ℤ)∣z-u) : A.card≤(n-1)/d+1 := by
  have inj : Set.InjOn Int.toNat (A : Set ℤ) := by
    intro x hx y hy eq
    have := (mem_ground n x).mp (sub hx)
    have := (mem_ground n y).mp (sub hy)
    omega
  rw [←Finset.card_image_of_injOn inj]
  apply APExterior50.actual_residue_interval_card (a:=u.toNat) (u:=1) (v:=n)
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    have := (mem_ground n z).mp (sub hz)
    exact Finset.mem_Icc.mpr (by omega)
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    apply Nat.modEq_of_dvd
    have := (mem_ground n z).mp (sub hz)
    have := (mem_ground n u).mp ug
    rw [Int.toNat_of_nonneg (by omega : 0≤z),Int.toNat_of_nonneg (by omega : 0≤u)]
    exact line z hz

def span (a k : ℕ) := 2*(a+(a+1)/2-(k+1))

/-- A shared exterior mark limits overlap on the coarser line. The two
cores would then occupy more sites in that residue than the ground allows. -/
theorem exclude {n a k d : ℕ} {F : Finset (Finset ℤ)} {S T P Q : Finset ℤ}
    {t u x : ℤ} (law : Legal (Ground n) F) (hs : S∈F) (ht : T∈F) (ne : S≠T)
    (core : MaximumAPCore T Q) (sub : P⊆S) (ap : APAt (d:ℤ) t P) (aq : APAt (↑(2*d:ℕ)) u Q)
    (pt : t∈P) (qu : u∈Q) (align : (d:ℤ)∣u-t) (g : n≤d*span a k)
    (p : a+1≤P.card) (q : a+1≤Q.card) (few : (T\Q).card≤k)
    (hit : x∈S) (mark : x∈T\Q) : False := by
  obtain ⟨R,inc,ar,size⟩ := half ap pt align
  have ar' : APAt (↑(2*d:ℕ)) u R := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using ar
  have bound := MarkedCoreEnds20258.marked_overlap law ht hs ne.symm (maximum_core_is_maximal core)
    (inc.trans sub) aq ar' mark hit few (by decide : 2≤2) (fun _ => StepClass208.ratio_two)
    (fun U hu i => core.2.2 U i hu)
  simp only [Nat.reduceSub,Nat.div_one] at bound
  have card := Finset.card_union_add_card_inter Q R
  have ug := law.1 T ht (core.1 qu)
  have count := on_line (d:=2*d) ug
    (Finset.union_subset (core.1.trans (law.1 T ht)) (inc.trans (sub.trans (law.1 S hs)))) (by
      intro z hz
      rcases Finset.mem_union.mp hz with h|h
      · exact apAt_dvd_sub aq qu h
      · obtain ⟨_,_,_,r⟩ := ar'
        exact ((r z).mp h).2.2)
  have nonneg : 0≤(((n-1)/(2*d):ℕ):ℤ) := by positivity
  have short : a+(a+1)/2-(k+1)≤(n-1)/(2*d) := by omega
  have dp := ap.1
  have le := (Nat.le_div_iff_mul_le (by omega : 0<2*d)).mp short
  have eq : d*span a k=(a+(a+1)/2-(k+1))*(2*d) := by unfold span; ring
  have := (mem_ground n _).mp ug
  omega

#print axioms exclude
end JSP233.DoubleWindow
