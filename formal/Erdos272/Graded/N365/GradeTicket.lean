module

public import Erdos272.Graded.N365.GradeRemote
import all Erdos272.Core.N712.GapCoreNear

@[expose] public section
namespace JSP233.GradeOrbit
open StarCompletion APGeometry IntrinsicTriples208 ActualAPCount208 TripleCodes208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {d p x y z a b c : ℤ} {S Q B : Finset ℤ}

open SourceBridge208 NearAP36 ActualRun200000 CoreNormal200000 PairPool200000
open ActualCorePairs200000 CorePairHull200000 RunTrace200000
variable {P : Finset ℤ} {E : ℕ}

variable {v k : ℤ} {T : Finset ℤ}

/-- A point followed, after one or more missing sites, by E consecutive sites. -/
def Ticket (E : ℕ) (v : ℤ) (S : Finset ℤ) (x : ℤ) :=
  x∈S ∧ (∀ y∈S,v∣y-x) ∧ ∃ k : ℤ, 2≤k ∧ k≤E ∧ x+v*(k-1)∉S ∧
    ∀ i : ℤ,k ≤ i → i < k+E → x+v*i∈S

def marked (E : ℕ) (S : Finset ℤ) :=
  ∃ (d : ℕ),0<d ∧ ∃ x,Ticket E (d:ℤ) S x ∨ Ticket E (-(d:ℤ)) S x

theorem mark (hp : MaximalAPCore S P) (atP : APAt d p P)
    (aligned : S⊆line S d p) (long : E≤P.card) (near : Close E S P d) : marked E S := by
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
  have info : Ticket E v S x := by
    refine ⟨xs,?_,k,two,bound,hole,?_⟩
    · intro t ht
      have h : d∣t-x := by
        simpa only [sub_sub_sub_cancel_right] using dvd_sub (Finset.mem_filter.mp (aligned ht)).2 dv
      rcases sg with rfl|rfl <;> simpa
    intro i il ih
    have g := hp.1 (grid (i-k).toNat (by omega))
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ i-(k:ℤ)),mul_sub,show
      x+v*k+(v*i-v*k)=x+v*i by ring] at g
  refine ⟨d.toNat,by omega,x,?_⟩
  rw [Int.toNat_of_nonneg hd.le]
  rcases sg with rfl|rfl <;> tauto

/-- With the same mark and orientation, the two runs would have two
consecutive common sites. Their intersection would fill the later hole. -/
private theorem conflict (ap : IsAP (S∩T)) (s : Ticket E v S x) (t : Ticket E v T x)
    (l : ℤ) (k2 : 2≤k) (kl : k≤l) (le : l≤E)
    (a : ∀ i : ℤ,k ≤ i → i < k+E → x+v*i∈S)
    (b : ∀ i : ℤ,l ≤ i → i < l+E → x+v*i∈T) (miss : x+v*(l-1)∉T) : False := by
  obtain ⟨u,p,r,_⟩ := (isAP_iff_exists_APAt _).mp ap
  have both (i : ℤ) (lo : l ≤ i) (hi : i≤l+1) : x+v*i∈S∩T :=
    Finset.mem_inter.mpr ⟨a _ (by omega) (by omega),b _ lo (by omega)⟩
  have hit := both l le_rfl (by omega)
  have dv := apAt_dvd_sub r hit (both (l+1) (by omega) le_rfl)
  rw [show x+v*(l+1)-(x+v*l)=v by ring] at dv
  apply miss
  refine (Finset.mem_inter.mp (GapCore.between r (Finset.mem_inter.mpr ⟨s.1,t.1⟩) hit
    ?_ (show u∣x+v*(l-1)-x by simpa using dvd_mul_of_dvd_left dv (l-1)))).2
  rcases le_total 0 v with h|h
  · left
    constructor <;> linarith only [h,mul_nonneg h (show 0≤l-1 by omega)]
  right
  constructor <;> linarith only [h,mul_nonpos_of_nonpos_of_nonneg h (show 0≤l-1 by omega)]

theorem unique {A : Finset (Finset ℤ)} {n : ℕ} (law : Legal (Ground n) A)
    (hs : S∈A) (ht : T∈A) (s : Ticket E v S x) (t : Ticket E v T x) : S=T := by
  obtain ⟨k,k2,ke,kh,ka⟩ := s.2.2
  obtain ⟨l,l2,le,lh,la⟩ := t.2.2
  by_contra ne
  rcases le_total k l with h|h
  · exact conflict (law.2 _ hs _ ht ne) s t l k2 h le ka la lh
  exact conflict (law.2 _ ht _ hs (Ne.symm ne)) t s k l2 h ke la ka kh

end
end JSP233.GradeOrbit
