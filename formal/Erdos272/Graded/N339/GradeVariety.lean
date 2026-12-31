module

public import Erdos272.Graded.N339.GradeFarBill
import all Erdos272.Graded.N365.GradeTicket
import all Erdos272.Graded.N365.GradeSideCount
import all Erdos272.Core.N712.GapCoreNear

@[expose] public section
namespace JSP233.GradeVariety
open StarCompletion APGeometry APCount41 SourceBridge208 GradeOrbit
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d p x y z a b c v : ℤ} {S T P : Finset ℤ} {E n t : ℕ}
    {A : Finset (Finset ℤ)}

def sign (E : ℕ) (d : ℤ) (S : Finset ℤ) (x : ℤ) :=
  Ticket E d (line S d x) x ∨ Ticket E (-d) (line S d x) x

def Tag (E : ℕ) (d : ℤ) (S : Finset ℤ) (x : ℤ) :=
  (others S d x).card≤1 ∧ sign E d S x

def mixed (E : ℕ) (S : Finset ℤ) := ∃ t : ℕ, 0<t ∧ ∃ x,Tag E t S x

theorem from_line (few : (others S d p).card≤1) (hit : marked E (line S d p)) :
    mixed E S := by
  obtain ⟨t,h,x,g⟩ := hit
  have same {v : ℤ} (sg : v=(t:ℤ) ∨ v= -(t:ℤ)) (i : Ticket E v (line S d p) x) :
      line S d p=line S t x := by
    obtain ⟨k,k2,ke,_,run⟩ := i.2.2
    have dvd : d∣v := by
      have diff := dvd_sub (Finset.mem_filter.mp (run (k+1) (by omega) (by omega))).2
        (Finset.mem_filter.mp (run k (by omega) (by omega))).2
      rwa [show x+v*(k+1)-p-(x+v*k-p)=v by ring] at diff
    ext y
    constructor
    · intro hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,by
        rcases sg with rfl|rfl <;> simpa using i.2.1 y hy⟩
    intro hy
    obtain ⟨s,a⟩ := Finset.mem_filter.mp hy
    have e : v∣y-x := by rcases sg with rfl|rfl <;> simpa
    exact Finset.mem_filter.mpr ⟨s,by
      rw [show y-p=y-x+(x-p) by omega]
      exact dvd_add (dvd.trans e) (Finset.mem_filter.mp i.1).2⟩
  have eq := g.elim (same (.inl rfl)) (same (.inr rfl))
  unfold others at few
  rw [eq] at g few
  exact ⟨t,h,x,few,g⟩

/-- The missing site belongs to the line, so the possible extra point
cannot repair it when two members carry the same mark. -/
private theorem clash (law : IsAP (S∩T)) (i : Ticket E v (line S d x) x)
    (j : Ticket E v (line T d x) x) (dv : d∣v) {k l : ℤ} (k2 : 2≤k) (kl : k≤l) (le : l≤E)
    (a : ∀ h : ℤ,k≤h → h<k+E → x+v*h∈line S d x)
    (b : ∀ h : ℤ,l≤h → h<l+E → x+v*h∈line T d x)
    (miss : x+v*(l-1)∉line T d x) : False := by
  obtain ⟨u,p,r,_⟩ := (isAP_iff_exists_APAt _).mp law
  have both (i : ℤ) (lo : l ≤ i) (hi : i≤l+1) : x+v*i∈S∩T :=
    Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (a _ (by omega) (by omega))).1,
      (Finset.mem_filter.mp (b _ lo (by omega))).1⟩
  have hit := both l le_rfl (by omega)
  have du := apAt_dvd_sub r hit (both (l+1) (by omega) le_rfl)
  rw [show x+v*(l+1)-(x+v*l)=v by ring] at du
  apply miss
  refine Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp (GapCore.between r (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp i.1).1,
      (Finset.mem_filter.mp j.1).1⟩) hit
    ?_ (show u∣x+v*(l-1)-x by simpa using dvd_mul_of_dvd_left du (l-1)))).2,by simpa using dvd_mul_of_dvd_left dv (l-1)⟩
  rcases le_total 0 v with h|h
  · left
    constructor <;> linarith only [h,mul_nonneg h (show 0≤l-1 by omega)]
  right
  constructor <;> linarith only [h,mul_nonpos_of_nonpos_of_nonneg h (show 0≤l-1 by omega)]

private theorem unique (law : Legal (Ground n) A) (hs : S∈A) (ht : T∈A)
    (dv : d∣v) (i : Ticket E v (line S d x) x) (j : Ticket E v (line T d x) x) : S=T := by
  obtain ⟨k,k2,ke,kh,ka⟩ := i.2.2
  obtain ⟨l,l2,le,lh,la⟩ := j.2.2
  by_contra ne
  rcases le_total k l with h|h
  · exact clash (law.2 _ hs _ ht ne) i j dv k2 h le ka la lh
  exact clash (law.2 _ ht _ hs (Ne.symm ne)) j i dv l2 h ke la ka kh

theorem per_side (law : Legal (Ground n) A) (pos : 0<t) (sg : v=(t:ℤ) ∨ v= -(t:ℤ))
    {r : ℤ} (f : Finset ℤ → ℤ)
    (ticks : ∀ S∈A,Ticket E v (line S t (f S)) (f S))
    (one : ∀ S∈A,f S%(t:ℤ)=r) : A.card≤(n-1)/t-E := by
  rcases A.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨T,ht,first⟩ := Finset.exists_min_image A f ne
  have lt (S) (hs : S∈A) : ∃ q : ℕ,f S-f T=(t:ℤ)*q ∧ q<(n-1)/t-E := by
    have div : (t:ℤ)∣f S-f T := Int.modEq_iff_dvd.mp ((one T ht).trans (one S hs).symm)
    obtain ⟨j,eq⟩ := div
    have low : 0≤j := nonneg_of_mul_nonneg_right
      (by rw [←eq];exact sub_nonneg.mpr (first S hs)) (by omega : 0<(t:ℤ))
    have L := GradeOrbit.span ((Finset.filter_subset ..).trans (law.1 T ht)) (ticks T ht) pos sg
    have R := GradeOrbit.span ((Finset.filter_subset ..).trans (law.1 S hs)) (ticks S hs) pos sg
    refine ⟨j.toNat,by rwa [Int.toNat_of_nonneg low],?_⟩
    have lim : (t:ℤ)*(j.toNat+E+1:ℕ)+1≤n := by
      push_cast
      rw [Int.toNat_of_nonneg low,add_assoc,mul_add]
      rcases sg with s|s <;> omega
    have b : t*(j.toNat+E+1)+1≤n := by exact_mod_cast lim
    rw [mul_comm] at b
    have c := (Nat.le_div_iff_mul_le pos).mpr (show (j.toNat+E+1)*t≤n-1 by omega)
    omega
  choose! g hg using lt
  rw [← Finset.card_range ((n-1)/t-E)]
  refine Finset.card_le_card_of_injOn g (fun S hs => Finset.mem_range.mpr (hg S hs).2) ?_
  intro S hs R hr e
  have b := (hg S hs).1
  rw [e,←(hg R hr).1] at b
  have l : f S=f R := by omega
  have dv : (t:ℤ)∣v := by rcases sg with rfl|rfl <;> simp
  have s := ticks S hs
  rw [l] at s
  exact unique law hs hr dv s (ticks R hr)

end
end JSP233.GradeVariety
