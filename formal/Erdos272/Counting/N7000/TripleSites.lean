module

public import Erdos272.Counting.N8000.DoubleBudget

@[expose] public section
namespace JSP233.TripleWindow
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

/-- A point repeated among three cores, two fine and one coarse, would
occupy at least this span in the common residue modulo twice the step. -/
def span (a k : ℕ) := 2*(a+2*((a+1)/2)-3*(k+1))

private theorem overlap {n d k : ℕ} {F : Finset (Finset ℤ)} {S T P Q : Finset ℤ}
    {u x : ℤ} (law : Legal (Ground n) F) (hs : S∈F) (ht : T∈F) (ne : S≠T)
    (core : MaximumAPCore T Q) (sub : P⊆S) (ap : APAt (d:ℤ) u P)
    (aq : APAt (d:ℤ) u Q) (few : (T\Q).card≤k) (hit : x∈S) (mark : x∈T\Q) :
    (Q∩P).card≤k+1 := by
  have cap := MarkedCoreEnds20258.marked_overlap law ht hs ne.symm (maximum_core_is_maximal core)
    sub aq ap mark hit few (by decide : 2≤2) (fun _ => StepClass208.ratio_two)
    (fun U hu i => core.2.2 U i hu)
  simp only [Nat.reduceSub,Nat.div_one] at cap
  omega

private theorem short {n a k d : ℕ} (pos : 0<d) (nz : 0<n) (g : n≤d*span a k) :
    (n-1)/(2*d)+1+3*(k+1)<a+1+2*((a+1)/2) := by
  have eq : d*span a k=(a+2*((a+1)/2)-3*(k+1))*(2*d) := by unfold span; ring
  have nonneg : (0:ℤ)≤(((n-1)/(2*d):ℕ):ℤ) := by positivity
  by_contra! no
  have lt := (Nat.le_div_iff_mul_le (by omega : 0<2*d)).mp
    (show a+2*((a+1)/2)-3*(k+1)≤(n-1)/(2*d) by omega)
  omega

open DoubleWindow (Pivot)
variable {n a k d : ℕ} {F A B : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ} {t u x : ℤ}

theorem coarse (law : Legal (Ground n) F) (core : ∀ S∈F,MaximumAPCore S (P S))
    (len : ∀S∈F,a+1≤(P S).card) (few : ∀ S∈F,(S\P S).card≤k)
    (q : Pivot F B P (2*d) u) (g : n≤d*span a k) :
    (B.filter (fun T => x∈T\P T)).card≤1 := by
  by_contra! bad
  obtain ⟨S,hs,T,ht,ne⟩ := Finset.one_lt_card.mp bad
  obtain ⟨s,l⟩ := Finset.mem_filter.mp hs
  obtain ⟨r,h⟩ := Finset.mem_filter.mp ht
  have sf := q.sub s
  have tf := q.sub r
  have cap := overlap law sf tf ne (core T tf) (core S sf).1 (q.line S s) (q.line T r)
    (few T tf) (Finset.mem_sdiff.mp l).1 h
  have ug := law.1 T tf ((core T tf).1 (q.hit T r))
  have count := on_line (d:=2*d) ug
    (Finset.union_subset ((core T tf).1.trans (law.1 T tf)) ((core S sf).1.trans (law.1 S sf))) (by
      intro z hz
      rcases Finset.mem_union.mp hz with m|m
      · exact apAt_dvd_sub (q.line T r) (q.hit T r) m
      · exact apAt_dvd_sub (q.line S s) (q.hit S s) m)
  have pos := (q.line S s).1
  have := (mem_ground n _).mp ug
  have tight := short (by omega : 0<d) (by omega) g
  have card := Finset.card_union_add_card_inter (P T) (P S)
  have ls := len S sf
  have lt := len T tf
  omega

theorem fine (law : Legal (Ground n) F) (core : ∀ S∈F,MaximumAPCore S (P S))
    (len : ∀S∈F,a+1≤(P S).card) (few : ∀ S∈F,(S\P S).card≤k)
    (p : Pivot F A P d t) (q : Pivot F B P (2*d) u) (g : n≤d*span a k)
    (ne : ∀S∈A,∀T∈B,S≠T) (align : (d:ℤ)∣u-t)
    (T : Finset ℤ) (hT : T∈B) (mark : x∈T\P T) :
    (A.filter (fun S => x∈S\P S)).card≤1 := by
  by_contra! bad
  obtain ⟨S,hs,U,hu,diff⟩ := Finset.one_lt_card.mp bad
  obtain ⟨s,l⟩ := Finset.mem_filter.mp hs
  obtain ⟨r,h⟩ := Finset.mem_filter.mp hu
  have sf := p.sub s
  have uf := p.sub r
  have tf := q.sub hT
  obtain ⟨R,rs,ar,rr⟩ := half (p.line S s) (p.hit S s) align
  obtain ⟨V,vu,av,vv⟩ := half (p.line U r) (p.hit U r) align
  have aR : APAt (↑(2*d:ℕ)) u R := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using ar
  have aV : APAt (↑(2*d:ℕ)) u V := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using av
  have cap := overlap law sf uf diff (core U uf) (core S sf).1 (p.line S s) (p.line U r)
    (few U uf) (Finset.mem_sdiff.mp l).1 h
  have rv := (Finset.card_le_card (Finset.inter_subset_inter vu rs)).trans cap
  have tr := overlap law sf tf (ne S s T hT) (core T tf) (rs.trans (core S sf).1) aR
    (q.line T hT) (few T tf) (Finset.mem_sdiff.mp l).1 mark
  have tv := overlap law uf tf (ne U r T hT) (core T tf) (vu.trans (core U uf).1) aV
    (q.line T hT) (few T tf) (Finset.mem_sdiff.mp h).1 mark
  have cap' : (P T∩(V∪R)).card ≤ 2*(k+1) := by
    rw [Finset.inter_union_distrib_left]
    have := Finset.card_union_le (P T∩V) (P T∩R)
    omega
  have ug := law.1 T tf ((core T tf).1 (q.hit T hT))
  have count := on_line (d:=2*d) ug
    (Finset.union_subset ((core T tf).1.trans (law.1 T tf)) (Finset.union_subset
      (vu.trans ((core U uf).1.trans (law.1 U uf))) (rs.trans ((core S sf).1.trans (law.1 S sf))))) (by
      intro z hz
      rcases Finset.mem_union.mp hz with m|m
      · exact apAt_dvd_sub (q.line T hT) (q.hit T hT) m
      rcases Finset.mem_union.mp m with b|b
      · obtain ⟨_,_,_,f⟩ := aV
        exact ((f z).mp b).2.2
      · obtain ⟨_,_,_,f⟩ := aR
        exact ((f z).mp b).2.2)
  have pos := (p.line S s).1
  have := (mem_ground n _).mp ug
  have tight := short (by omega : 0<d) (by omega) g
  have card := Finset.card_union_add_card_inter (P T) (V∪R)
  have both := Finset.card_union_add_card_inter V R
  have ls := len S sf
  have lu := len U uf
  have lt := len T tf
  omega

#print axioms fine
end JSP233.TripleWindow
