module

public import Erdos272.Graded.N365.GradeOrbit

@[expose] public section
namespace JSP233.GradeOrbit
open StarCompletion APGeometry IntrinsicTriples208 ActualAPCount208 TripleCodes208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {d p x y z a b c : ℤ} {S Q B : Finset ℤ}

/-- The two extreme exterior points are h steps apart. There can be
at most one more site at either end of a shortest progression. -/
def codes (h : ℕ) :=
  ((Finset.range 2) ×ˢ (Finset.range 2) ×ˢ (Finset.range (h+2))).filter fun t =>
    let q := t.1+h+t.2.1
    2≤q ∧ t.2.2∈Indices q

def patterns (h : ℕ) (x u : ℤ) :=
  (codes h).image fun t =>
    let z := x-(t.1:ℤ)*u
    ({z,z+(t.2.2:ℤ)*u,z+((t.1+h+t.2.1:ℕ):ℤ)*u} : Finset ℤ)

theorem sizes : (codes 1).card=4 ∧ (codes 2).card=7 ∧
    (codes 3).card=10 ∧ (codes 4).card=12 := by decide +kernel

theorem room {h : ℕ} (x u : ℤ) : (patterns h x u).card≤(codes h).card :=
  Finset.card_image_le

namespace Arc
variable (A : Arc S Q)

theorem pattern {h : ℕ} (l : 0≤a) (r : a≤1) (v : a+h≤A.q) (w : (A.q:ℤ)≤a+h+1) :
    Q∈patterns h (A.atIndex a) A.step := by
  let f := a.toNat
  let g := ((A.q:ℤ)-a-h).toNat
  have eq : f+h+g=A.q := by unfold f g; omega
  have co : (f,g,A.i)∈codes h := by
    have m := Finset.mem_range.mp (Finset.mem_filter.mp A.cop).1
    simp only [codes,Finset.mem_filter,Finset.mem_product,Finset.mem_range,eq]
    exact ⟨⟨by unfold f;omega,by unfold g;omega,by omega⟩,A.long,A.cop⟩
  refine Finset.mem_image.mpr ⟨_,co,?_⟩
  dsimp only
  rw [eq,show A.atIndex a-(f:ℤ)*A.step=A.base by unfold atIndex f; rw [Int.toNat_of_nonneg l];omega]
  exact A.triple.symm

theorem bounds (ha : a∈A.outside d p) (hb : b∈A.outside d p)
    (span : ∀ j∈A.outside d p, a≤j ∧ j≤b) :
    0≤a ∧ a≤1 ∧ b≤A.q ∧ (A.q:ℤ)≤b+1 := by
  have lb := A.index ha
  have rb := A.index hb
  have n := A.long
  have ne : (A.outside d p).Nonempty := ⟨_,ha⟩
  have left := A.next ne (a:=0) (by decide) (by omega)
  have right := A.next ne (a:=(A.q:ℤ)-1) (by omega) (by omega)
  refine ⟨lb.1,?_,rb.2.1,?_⟩
  · rcases left with h|h <;> have := span _ h <;> omega
  · rcases right with h|h <;> have := span _ h <;> omega

theorem gap (ha : a∈A.outside d p) (hb : b∈A.outside d p) (ab : a<b)
    (skip : ∀ j∈A.outside d p, j≤a ∨ b≤j) : b=a+1 ∨ b=a+2 := by
  have lb := A.index ha
  have rb := A.index hb
  by_contra! no
  rcases A.next ⟨_,ha⟩ (a:=a+1) (by omega) (by omega) with h|h <;>
    have := skip _ h <;> omega

theorem stepEq (ab : b=a+1) : A.atIndex b-A.atIndex a=A.step := by
  rw [ab]; unfold atIndex; ring

theorem twiceEq (ab : b=a+2) : A.atIndex b-A.atIndex a=2*A.step := by
  rw [ab]; unfold atIndex; ring

/-- A gap of two positions with an extra on-line site forces the two
exterior points to be congruent. -/
theorem pairData (ab : a<b) (two : A.outside d p={a,b}) :
    (b=a+1 ∧ ¬d ∣ A.step) ∨
    (b=a+2 ∧ (d ∣ 2*A.step ∨ (a=0 ∧ A.q=2 ∧ A.atIndex (a+1)∈line S d p))) := by
  have ha : a∈A.outside d p := by rw [two];simp
  have hb : b∈A.outside d p := by rw [two];simp
  obtain ⟨l,r,v,w⟩ := A.bounds ha hb (by simp only [two,Finset.mem_insert,Finset.mem_singleton];intros;omega)
  have n := A.long
  rcases A.gap ha hb ab (by simp only [two,Finset.mem_insert,Finset.mem_singleton];intros;omega) with g|g
  · left
    refine ⟨g,fun st => ?_⟩
    have e := A.allOff (b:=0) ha st (by decide) (by omega)
    have f := A.allOff (b:=A.q) ha st (by omega) le_rfl
    simp only [two,Finset.mem_insert,Finset.mem_singleton] at e f
    omega
  right
  refine ⟨g,?_⟩
  have mid := A.onSite (a:=a+1) (d:=d) (p:=p) (by omega) (by omega)
    (by simp only [two,Finset.mem_insert,Finset.mem_singleton];omega)
  by_cases s : 0<a
  · have pre := A.onSite (a:=a-1) (d:=d) (p:=p) (by omega) (by omega)
      (by simp only [two,Finset.mem_insert,Finset.mem_singleton];omega)
    left
    convert dvd_sub mid pre using 1
    unfold atIndex; ring
  by_cases z : b<A.q
  · have post := A.onSite (a:=b+1) (d:=d) (p:=p) (by omega) (by omega)
      (by simp only [two,Finset.mem_insert,Finset.mem_singleton];omega)
    left
    convert dvd_sub post mid using 1
    rw [g]; unfold atIndex; ring
  exact .inr ⟨by omega,by omega,Finset.mem_filter.mpr ⟨A.sub _ (by omega) (by omega),mid⟩⟩

end Arc

def pairFee (d x y : ℤ) := if d ∣ y-x then 7 else 5

theorem pair (d p : ℤ) (S : Finset ℤ) (xy : x<y) :
    (bucket S d p {x,y}).card≤pairFee d x y := by
  by_cases same : d ∣ y-x
  · rw [pairFee,ite_eq_left same,←sizes.2.1]
    refine (Finset.card_le_card ?_).trans (room x ((y-x)/2))
    intro Q hQ
    obtain ⟨_,A,h⟩ := Finset.mem_filter.mp hQ
    obtain ⟨a,b,rfl,rfl,ab,two⟩ := A.twoSites h xy
    rcases A.pairData ab two with ⟨g,no⟩|⟨g,_⟩
    · exact False.elim (no ((A.stepEq g) ▸ same))
    have ha : a∈A.outside d p := by rw [two];simp
    have hb : b∈A.outside d p := by rw [two];simp
    obtain ⟨l,r,v,w⟩ := A.bounds ha hb (by simp only [two,Finset.mem_insert,Finset.mem_singleton];intros;omega)
    rw [A.twiceEq g,show 2*A.step/2=A.step by omega]
    exact A.pattern l r (by omega) (by omega)
  rw [pairFee,ite_eq_right same]
  let C := patterns 1 x (y-x)
  let M : Finset ℤ := {x,x+(y-x)/2,y}
  have pay : C.card≤4 := (room ..).trans_eq sizes.1
  apply le_trans (b:=(insert M C).card) _ ((Finset.card_insert_le ..).trans (by omega))
  apply Finset.card_le_card
  intro Q hQ
  obtain ⟨_,A,h⟩ := Finset.mem_filter.mp hQ
  unfold C M
  obtain ⟨a,b,rfl,rfl,ab,two⟩ := A.twoSites h xy
  have ha : a∈A.outside d p := by rw [two];simp
  have hb : b∈A.outside d p := by rw [two];simp
  obtain ⟨l,r,v,w⟩ := A.bounds ha hb (by simp only [two,Finset.mem_insert,Finset.mem_singleton];intros;omega)
  rcases A.pairData ab two with ⟨g,_⟩|⟨g,c⟩
  · rw [A.stepEq g]
    exact Finset.mem_insert_of_mem (A.pattern l r (by omega) (by omega))
  rw [A.twiceEq g] at same
  obtain ⟨z,q,_⟩ := c.resolve_left same
  have i : A.i=1 := by
    have f := A.cop
    rw [q,show Indices 2={1} by decide +kernel] at f
    exact Finset.mem_singleton.mp f
  apply Finset.mem_insert.mpr
  left
  refine A.triple.trans ?_
  rw [A.twiceEq g, show 2*A.step/2=A.step by omega,g,z,i,q]
  simp [Arc.atIndex,two_mul]

end
end JSP233.GradeOrbit
