module

public import Erdos272.Graded.N365.GradeAngles

@[expose] public section
namespace JSP233.GradeOrbit
open StarCompletion APGeometry IntrinsicTriples208 ActualAPCount208 TripleCodes208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {d p x y z a b c : ℤ} {S Q B : Finset ℤ}

/-- A triple with three exterior sites on its shortest progression can
only have gap ratio 1, 2 or 1/2. The first two exterior sites determine
the step, except when all three are congruent on the same line. -/
def bank (d x y z : ℤ) : Finset (Finset ℤ) :=
  if d ∣ y-x ∧ d ∣ z-y then
    if y-x=z-y then insert {x,y,z} (patterns 4 x ((y-x)/2)) else ∅
  else if y-x=z-y then patterns 2 x (y-x)
  else patterns 3 x (min (y-x) (z-y))

namespace Arc
variable (A : Arc S Q)

theorem threeBound (ab : a<b) (bc : b<c)
    (t : A.outside d p={a,b,c}) :
    Q∈bank d (A.atIndex a) (A.atIndex b) (A.atIndex c) := by
  have ha : a∈A.outside d p := by rw [t];simp
  have hb : b∈A.outside d p := by rw [t];simp
  have hc : c∈A.outside d p := by rw [t];simp
  obtain ⟨l,r,v,w⟩ := A.bounds ha hc (by simp only [t,Finset.mem_insert,Finset.mem_singleton];intros;omega)
  have fst := A.gap ha hb ab (by simp only [t,Finset.mem_insert,Finset.mem_singleton];intros;omega)
  have snd := A.gap hb hc bc (by simp only [t,Finset.mem_insert,Finset.mem_singleton];intros;omega)
  have step := A.pos
  have all (h : d ∣ A.step) : A.q=2 ∧ a=0 ∧ b=1 ∧ c=2 := by
    have k0 := A.allOff (b:=0) ha h (by decide) (by omega)
    have k1 := A.allOff (b:=1) ha h (by decide) (by omega)
    have k2 := A.allOff (b:=2) ha h (by decide) (by omega)
    have kq := A.allOff (b:=A.q) ha h (by omega) le_rfl
    simp only [t,Finset.mem_insert,Finset.mem_singleton] at k0 k1 k2 kq
    omega
  unfold bank
  rcases fst with i|i <;> rcases snd with j|j
  · simp only [A.stepEq i,A.stepEq j,ite_true]
    split
    · next h =>
      obtain ⟨q,rfl,rfl,rfl⟩ := all h.1
      have u : A.i=1 := by
        have f := A.cop
        rw [q,show Indices 2={1} by decide +kernel] at f
        exact Finset.mem_singleton.mp f
      refine Finset.mem_insert.mpr (.inl (A.triple.trans ?_))
      simp [atIndex,q,u]
    exact A.pattern (h:=2) l r (by omega) (by omega)
  · have no : ¬d ∣ A.step := fun h => by have := all h;omega
    rw [A.stepEq i,A.twiceEq j,ite_eq_right (fun h => no h.1),
      ite_eq_right (show A.step≠2*A.step by omega),min_eq_left (by omega)]
    exact A.pattern l r (by omega) (by omega)
  · have no : ¬d ∣ A.step := fun h => by have := all h;omega
    rw [A.twiceEq i,A.stepEq j,ite_eq_right (fun h => no h.2),
      ite_eq_right (show 2*A.step≠A.step by omega),min_eq_right (by omega)]
    exact A.pattern l r (by omega) (by omega)
  · have u := A.onSite (a:=a+1) (d:=d) (p:=p) (by omega) (by omega)
      (by simp only [t,Finset.mem_insert,Finset.mem_singleton];omega)
    have e := A.onSite (a:=b+1) (d:=d) (p:=p) (by omega) (by omega)
      (by simp only [t,Finset.mem_insert,Finset.mem_singleton];omega)
    have dvd : d ∣ 2*A.step := by
      convert dvd_sub e u using 1
      rw [i]; unfold atIndex; ring
    rw [A.twiceEq i,A.twiceEq j,ite_eq_left (And.intro dvd dvd),ite_eq_left rfl,
      show 2*A.step/2=A.step by omega]
    exact Finset.mem_insert_of_mem (A.pattern l r (by omega) (by omega))

end Arc

/-- In a monochromatic three-term progression the outside pair of
endpoints cannot be the two exterior sites of a separate run. -/
theorem unavailable (xy : x<y) (yz : y<z) (mid : y-x=z-y) (same : d ∣ y-x)
    (off : y∈others S d p) : (bucket S d p {x,z}).card=0 := by
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro Q mem
  obtain ⟨_,A,f⟩ := Finset.mem_filter.mp mem
  obtain ⟨a,b,rfl,rfl,ab,t⟩ := A.twoSites f (xy.trans yz)
  have eq : A.atIndex b-A.atIndex a=2*(y-A.atIndex a) := by omega
  rcases A.pairData ab t with ⟨g,no⟩|⟨g,_⟩
  · apply no
    rw [←A.stepEq g,eq]
    exact dvd_mul_of_dvd_right same _
  have e := A.twiceEq g
  have u : A.atIndex (a+1)=y := by
    rw [show A.atIndex (a+1)=A.atIndex a+A.step by unfold Arc.atIndex;ring]
    omega
  have by0 : a+1∈A.outside d p := by
    have i := A.index (show a∈A.outside d p by rw [t];simp)
    have j := A.index (show b∈A.outside d p by rw [t];simp)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    rw [u]
    exact fun h => (Finset.mem_sdiff.mp off).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp off).1,h⟩)
  simp only [t,Finset.mem_insert,Finset.mem_singleton] at by0
  omega

theorem combined (xy : x<y) (yz : y<z) (off : y∈others S d p) :
    (bucket S d p {x,y}).card+(bucket S d p {x,z}).card+
      (bucket S d p {y,z}).card+(bucket S d p {x,y,z}).card≤27 := by
  have h1 := pair d p S xy
  have h2 := pair d p S (xy.trans yz)
  have h3 := pair d p S yz
  have h4 : (bucket S d p {x,y,z}).card≤(bank d x y z).card := by
    apply Finset.card_le_card
    intro Q h
    obtain ⟨_,A,g⟩ := Finset.mem_filter.mp h
    obtain ⟨a,b,c,rfl,rfl,rfl,i,j,t⟩ := A.threeSites g xy yz
    exact A.threeBound i j t
  unfold pairFee at *
  by_cases h : d ∣ y-x ∧ d ∣ z-y
  · rw [bank,ite_eq_left h] at h4
    split at h4
    · next eq =>
      have z0 := unavailable xy yz eq h.1 off
      have b : (insert {x,y,z} (patterns 4 x ((y-x)/2))).card≤13 :=
        (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((room ..).trans_eq sizes.2.2.2))
      split_ifs at h1 h3 <;> omega
    rw [Finset.card_empty] at h4
    split_ifs at h1 h2 h3 <;> omega
  have cap : (bank d x y z).card≤10 := by
    rw [bank,ite_eq_right h]
    split
    · exact (room ..).trans (by rw [sizes.2.1];decide)
    exact (room ..).trans_eq sizes.2.2.1
  have l (A : d ∣ y-x) (B : d ∣ z-x) : d ∣ z-y := by
    rw [show z-y=z-x-(y-x) by omega]; exact dvd_sub B A
  have r (A : d ∣ z-y) (B : d ∣ z-x) : d ∣ y-x := by
    rw [show y-x=z-x-(z-y) by omega]; exact dvd_sub B A
  split_ifs at h1 h2 h3 <;> first | omega | tauto

end
end JSP233.GradeOrbit
