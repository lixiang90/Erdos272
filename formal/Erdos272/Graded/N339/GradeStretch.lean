module

public import Erdos272.Graded.N339.GradeRing
import all Erdos272.Core.N712.GapCoreNear

@[expose] public section
namespace JSP233.GradeOrbit
open StarCompletion APGeometry IntrinsicTriples208 ActualAPCount208 TripleCodes208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {d p x y z a b c : ℤ} {S Q B : Finset ℤ}

open SourceBridge208 NearAP36 ActualRun200000 CoreNormal200000 PairPool200000
open ActualCorePairs200000 CorePairHull200000 RunTrace200000
variable {P : Finset ℤ} {E : ℕ}

variable {v : ℤ} {l n : ℕ}

/-- A single exterior point followed by a full core. The last index
r belongs to the core, and every point has index between 0 and r. -/
structure Stretch (E : ℕ) (v : ℤ) (S : Finset ℤ) (x k r : ℤ) : Prop where
  base : x∈S
  gap : 2≤k
  short : k≤E
  long : k+E≤r+1
  absent : x+v*(k-1)∉S
  run : ∀ i : ℤ,k ≤ i → i≤r → x+v*i∈S
  all : ∀ z∈S,∃ i : ℤ,(i=0 ∨ k ≤ i) ∧ i≤r ∧ z=x+v*i

def endMark (l E : ℕ) (S : Finset ℤ) :=
  ∃ d : ℕ,0<d ∧ ∃ x k r : ℤ, (l:ℤ)≤r ∧
    (Stretch E (d:ℤ) S x k r ∨ Stretch E (-(d:ℤ)) S x k r)

theorem select_end (hp : MaximalAPCore S P) (atP : APAt d p P)
    (aligned : S⊆line S d p) (one : (S\P).card=1) (low : l≤P.card+1)
    (long : E≤P.card) (near : Close E S P d) : endMark l E S := by
  obtain ⟨x,hx,y,hy,lo,hi⟩ := near
  obtain ⟨xs,xp⟩ := Finset.mem_sdiff.mp hx
  have hd := atP.1
  have dv := (Finset.mem_filter.mp (aligned xs)).2
  obtain ⟨v,k,sg,pos,grid,side⟩ := GapCore.orient atP ⟨y,hy⟩ xp dv
  have first := grid 0 (Finset.card_pos.mpr ⟨y,hy⟩)
  simp only [Nat.cast_zero,mul_zero,add_zero] at first
  have hole : x+v*((k:ℤ)-1)∉S := by
    rw [show x+v*((k:ℤ)-1)=x+v*k-v by ring]
    apply GapCore.missing hp atP first sg
    intro m
    rcases side _ m with h|h <;> omega
  have bound : (k:ℤ)≤E := by
    apply le_of_mul_le_mul_left _ hd
    rcases side y hy with h|h
    · rw [show v=d by omega] at h;omega
    rw [show v= -d by omega,neg_mul] at h;omega
  have two : 2≤(k:ℤ) := by
    by_contra! h
    rw [show (k:ℤ)-1=0 by omega,mul_zero,add_zero] at hole
    contradiction
  let r : ℤ := k+(P.card:ℤ)-1
  have nz : v≠0 := by omega
  have full (i : ℤ) (il : k≤ i) (ih : i≤r) : x+v*i∈P := by
    have g := grid (i-k).toNat (by unfold r at ih;omega)
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ i-(k:ℤ)),mul_sub,show
      x+v*k+(v*i-v*k)=x+v*i by ring] at g
  have all (z : ℤ) (hz : z∈S) : ∃ i : ℤ,(i=0 ∨ k ≤ i) ∧ i≤r ∧ z=x+v*i := by
    by_cases m : z∈P
    · let f := fun i : ℕ => x+v*k+v*(i:ℤ)
      have inj : Function.Injective f := by
        intro i j eq
        have : (i:ℤ)=(j:ℤ) := mul_left_cancel₀ nz (add_left_cancel eq)
        omega
      have eq : (Finset.range P.card).image f=P := by
        apply Finset.eq_of_subset_of_card_le
        · intro a ha
          obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
          exact grid i (Finset.mem_range.mp hi)
        rw [Finset.card_image_of_injective _ inj,Finset.card_range]
      have e : z∈(Finset.range P.card).image f := by rwa [eq]
      obtain ⟨i,hi,eqn⟩ := Finset.mem_image.mp e
      have := Finset.mem_range.mp hi
      refine ⟨k+(i:ℤ),by omega,by unfold r;omega,?_⟩
      rw [←eqn,mul_add,←add_assoc]
    have e := Finset.card_le_one.mp one.le z (Finset.mem_sdiff.mpr ⟨hz,m⟩) x hx
    exact ⟨0,.inl rfl,by unfold r;omega,by simp [e]⟩
  have mark : Stretch E v S x k r :=
    ⟨xs,two,bound,by unfold r;omega,hole,fun i a b => hp.1 (full i a b),all⟩
  refine ⟨d.toNat,by omega,x,k,r,by unfold r;omega,?_⟩
  rw [Int.toNat_of_nonneg hd.le]
  rcases sg with rfl|rfl <;> tauto

end
end JSP233.GradeOrbit
