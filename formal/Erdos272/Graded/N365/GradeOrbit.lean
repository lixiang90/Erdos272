module

public import Erdos272.Counting.TripleCodes208
public import Erdos272.Graded.N400.GradeNear

@[expose] public section
namespace JSP233.GradeOrbit
open StarCompletion APGeometry IntrinsicTriples208 ActualAPCount208 TripleCodes208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {d p x y z a b c : ℤ} {S Q B : Finset ℤ}

/-- Split a source into one residue class and its complement. -/
def line (S : Finset ℤ) (d p : ℤ) := S.filter fun x => d ∣ x-p
def others (S : Finset ℤ) (d p : ℤ) := S \ line S d p

/-- The shortest progression containing a covered triple. -/
structure Arc (S Q : Finset ℤ) where
  base : ℤ
  step : ℤ
  q : ℕ
  i : ℕ
  pos : 0<step
  long : 2≤q
  cop : i∈Indices q
  sub : ∀ j : ℤ,0≤j → j≤q → base+j*step∈S
  triple : Q={base,base+(i:ℤ)*step,base+(q:ℤ)*step}

theorem arc (h : Q∈Covered S) : Nonempty (Arc S Q) := by
  obtain ⟨m,R,g,h,k⟩ := Finset.mem_filter.mp h
  obtain ⟨q,l,_,t,ht,i,hi,rfl⟩ := covered_triple_code (Finset.mem_powersetCard.mp m).2 g h k
  obtain ⟨_,_,lt,filled⟩ := mem_codes.mp ht
  refine ⟨Point t q,t.2-t.1,q,i,by omega,l,hi,?_,?_⟩
  · intro j hj hjq
    have eq : Point t q+j*(t.2-t.1)=Point t (q-j.toNat) := by
      unfold Point
      rw [show ((q-j.toNat:ℕ):ℤ)=(q:ℤ)-j by omega]
      ring
    rw [eq]
    exact filled _ (Nat.sub_le ..)
  · unfold Triple
    rw [show Point t q+(q:ℤ)*(t.2-t.1)=t.2 by unfold Point;omega]

namespace Arc

variable (A : Arc S Q)

def atIndex (j : ℤ) := A.base+j*A.step

theorem strict : StrictMono A.atIndex := fun _ _ h =>
  add_lt_add_right (mul_lt_mul_of_pos_right h A.pos) _

def outside (d p : ℤ) := (Finset.Icc (0:ℤ) A.q).filter (fun j => ¬d ∣ A.atIndex j-p)
def sites (d p : ℤ) := (A.outside d p).image A.atIndex

theorem inside : A.sites d p⊆others S d p := by
  intro t ht
  obtain ⟨j,m,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨r,no⟩ := Finset.mem_filter.mp m
  exact Finset.mem_sdiff.mpr ⟨A.sub j (Finset.mem_Icc.mp r).1 (Finset.mem_Icc.mp r).2,
    fun h => no (Finset.mem_filter.mp h).2⟩

theorem cardinal : (A.sites d p).card=(A.outside d p).card :=
  Finset.card_image_of_injective _ A.strict.injective

theorem index (ha : a∈A.outside d p) : 0≤a ∧ a≤A.q ∧ ¬d ∣ A.atIndex a-p := by
  simpa only [outside,Finset.mem_filter,Finset.mem_Icc,and_assoc] using ha

theorem site_iff : A.atIndex a∈A.sites d p ↔ a∈A.outside d p :=
  ⟨fun h => by
    obtain ⟨j,m,e⟩ := Finset.mem_image.mp h
    exact A.strict.injective e ▸ m,
    fun h => Finset.mem_image_of_mem _ h⟩

theorem onSite (l : 0≤a) (r : a≤A.q) (no : a∉A.outside d p) : d ∣ A.atIndex a-p := by
  by_contra off
  exact no (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨l,r⟩,off⟩)

theorem allOff (ha : a∈A.outside d p) (step : d ∣ A.step)
    (l : 0≤b) (r : b≤A.q) : b∈A.outside d p := by
  by_contra no
  apply (A.index ha).2.2
  have eq : A.atIndex a-p=A.atIndex b-p+(a-b)*A.step := by unfold atIndex; ring
  rw [eq]
  exact dvd_add (A.onSite l r no) (dvd_mul_of_dvd_right step _)

/-- No two consecutive sites on this walk can both be on the line. -/
theorem next (h : (A.outside d p).Nonempty) (l : 0≤a) (r : a+1≤A.q) :
    a∈A.outside d p ∨ a+1∈A.outside d p := by
  obtain ⟨j,m⟩ := h
  by_contra! no
  have step := dvd_sub (A.onSite (by omega) r no.2) (A.onSite l (by omega) no.1)
  rw [show A.atIndex (a+1)-p-(A.atIndex a-p)=A.step by unfold atIndex; ring] at step
  exact no.1 (A.allOff m step l (by omega))

theorem twoSites (h : A.sites d p={x,y}) (xy : x<y) :
    ∃ a b, A.atIndex a=x ∧ A.atIndex b=y ∧ a<b ∧ A.outside d p={a,b} := by
  obtain ⟨a,_,l⟩ := Finset.mem_image.mp (show x∈A.sites d p by rw [h];simp)
  obtain ⟨b,_,r⟩ := Finset.mem_image.mp (show y∈A.sites d p by rw [h];simp)
  refine ⟨a,b,l,r,A.strict.lt_iff_lt.mp (by rwa [l,r]),?_⟩
  ext i
  rw [←A.site_iff,h,←l,←r]
  simp only [Finset.mem_insert,Finset.mem_singleton,A.strict.injective.eq_iff]

theorem threeSites (h : A.sites d p={x,y,z}) (xy : x<y) (yz : y<z) :
    ∃ a b c, A.atIndex a=x ∧ A.atIndex b=y ∧ A.atIndex c=z ∧ a<b ∧ b<c ∧
     A.outside d p={a,b,c} := by
  obtain ⟨a,_,l⟩ := Finset.mem_image.mp (show x∈A.sites d p by rw [h];simp)
  obtain ⟨b,_,r⟩ := Finset.mem_image.mp (show y∈A.sites d p by rw [h];simp)
  obtain ⟨c,_,u⟩ := Finset.mem_image.mp (show z∈A.sites d p by rw [h];simp)
  refine ⟨a,b,c,l,r,u,A.strict.lt_iff_lt.mp (by rwa [l,r]),A.strict.lt_iff_lt.mp (by rwa [r,u]),?_⟩
  ext i
  rw [←A.site_iff,h,←l,←r,←u]
  simp only [Finset.mem_insert,Finset.mem_singleton,A.strict.injective.eq_iff]

end Arc

def bucket (S : Finset ℤ) (d p : ℤ) (B : Finset ℤ) :=
  (Covered S).filter fun Q => ∃ A : Arc S Q,A.sites d p=B

end
end JSP233.GradeOrbit
