module

public import Erdos272.Counting.N1800.CosetTail

@[expose] public section
namespace JSP233.CosetWindow
open StarCompletion APGeometry APCount41 MarkedPairCount20258
open scoped Classical BigOperators
set_option autoImplicit false

def reduction (k : ℕ) := if k=1 then 5 else 6

/-- For short residue classes, each class has a common core point.
If a large class occurs, every survivor must spend a mark on that class. -/
theorem pivot {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ} {n a k d s u : ℕ}
    (stride : (n-1)/d+1≤2*a) (positive : 0<k)
    (sub : ∀ S∈A,P S⊆Ground n)
    (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S)) (large : ∀ S∈A,a+1≤(P S).card)
    (meet : ∀ S∈A,∀ T∈A,(S∩T).Nonempty)
    (size : ∀ S∈A,S.card≤s) (len : ∀ S∈A,(P S).card≤S.card)
    (few : ∀ S∈A,(S\P S).card≤k)
    (pair : ∀ t x,((A.filter (fun S => t∈P S)).filter (fun S => x∈S\P S)).card≤1)
    (outer : ∀ x,(A.filter (fun S => x∈S\P S)).card≤u) :
    ∃ t,(A.filter (fun S => t∉P S)).card + reduction k*s ≤ 2*(k+1)*(2*s)+k*u := by
  classical
  let Q := line n d
  let C (z : ℤ) := A.filter fun S => (P S∩Q z).Nonempty
  have inc {z} : C z⊆A := Finset.filter_subset _ _
  have full {z S} (mem : S∈C z) : P S⊆Q z := by
    obtain ⟨hs,y,hy⟩ := Finset.mem_filter.mp mem
    obtain ⟨ys,yq⟩ := Finset.mem_inter.mp hy
    obtain ⟨p,ap⟩ := step S hs
    intro x hx
    exact Finset.mem_filter.mpr ⟨sub S hs hx, by
      rw [show x-z=x-y+(y-z) by omega]
      exact dvd_add (apAt_dvd_sub ap ys hx) (Finset.mem_filter.mp yq).2⟩
  have through {S z} (hs : S∈A) (hz : z∈P S) : S∈C z :=
    Finset.mem_filter.mpr ⟨hs,z,Finset.mem_inter.mpr ⟨hz,
      Finset.mem_filter.mpr ⟨sub S hs hz,by simp⟩⟩⟩
  have commonPoint (z) (hz : z∈Ground n) : ∃ t,∀ S∈C z,t∈P S :=
    common (fun S hs => step S (inc hs)) (fun S hs => large S (inc hs))
      ((line_card hz).trans stride) (fun _ hs => full hs)
  have tail (R : Finset (Finset ℤ)) (inside : R⊆A) (J : Finset ℤ) (b D : ℕ)
      (free : ∀ S∈R,((S\P S)\J).card≤b)
      (avoid : ∀ S∈R,∀ x∈P S,x∉J)
      (depth : ∀ t,(R.filter (fun S => t∈P S)).card≤D) :
      R.card≤(2*b+1)*D+k*u := by
    apply sparse (fun S hs T ht => meet S (inside hs) T (inside ht))
      (fun S hs => few S (inside hs)) free avoid depth ?_
      (fun x => (Finset.card_le_card (Finset.filter_subset_filter _ inside)).trans (outer x))
    intro S hs
    have h := inside hs
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<(P S).card by have := large S h; omega)
    obtain ⟨t,ht⟩ := commonPoint z (sub S h hz)
    apply (Finset.card_le_card ?_).trans (depth t)
    intro T hm
    obtain ⟨hr,x,hx⟩ := Finset.mem_filter.mp hm
    obtain ⟨xs,xt⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_filter.mpr ⟨hr,ht T (Finset.mem_filter.mpr
      ⟨inside hr,x,Finset.mem_inter.mpr ⟨xt,full (through h hz) xs⟩⟩)⟩
  by_cases heavy : ∃ z∈Ground n,s<(C z).card
  swap
  · have depth (t) : (A.filter (fun S => t∈P S)).card≤s := by
      by_cases tg : t∈Ground n
      · apply (Finset.card_le_card ?_).trans (le_of_not_gt (fun gt => heavy ⟨t,tg,gt⟩))
        intro S hs
        exact through (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2
      · have empty : A.filter (fun S => t∈P S)=∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro S hs
          exact tg (sub S (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2)
        simp [empty]
    have bound := tail A (Finset.Subset.refl _) ∅ k s
      (fun S hs => by simpa using few S hs) (by simp) depth
    refine ⟨0,(Nat.add_le_add_right (Finset.card_filter_le ..) _).trans ?_⟩
    have h : reduction k≤2*k+3 := by unfold reduction; split <;> omega
    nlinarith only [bound,Nat.mul_le_mul_right s h]
  obtain ⟨z,hz,many⟩ := heavy
  obtain ⟨t,point⟩ := commonPoint z hz
  let R := A.filter fun S => t∉P S
  have inside : R⊆A := Finset.filter_subset _ _
  have avoid (S) (hs : S∈R) (x) (xp : x∈P S) (xq : x∈Q z) : False :=
    (Finset.mem_filter.mp hs).2 (point S (Finset.mem_filter.mpr
      ⟨inside hs,x,Finset.mem_inter.mpr ⟨xp,xq⟩⟩))
  have paid (S) (hs : S∈R) : (Q z∩(S\P S)).Nonempty := by
    by_contra miss
    have bound := hits (C z) S (fun T => T\P T) (v:=1) (by
      intro x _
      apply (Finset.card_le_card ?_).trans (pair t x)
      intro T ht
      obtain ⟨m,h⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨inc m,point T m⟩,h⟩)
    have incl : C z⊆(C z).filter (fun T => (S∩(T\P T)).Nonempty) := by
      intro T ht
      obtain ⟨x,hx⟩ := meet S (inside hs) T (inc ht)
      obtain ⟨xs,xt⟩ := Finset.mem_inter.mp hx
      refine Finset.mem_filter.mpr ⟨ht,x,Finset.mem_inter.mpr ⟨xs,Finset.mem_sdiff.mpr ⟨xt,?_⟩⟩⟩
      intro xp
      have xq := full ht xp
      exact miss ⟨x,Finset.mem_inter.mpr ⟨xq,Finset.mem_sdiff.mpr ⟨xs,fun h => avoid S hs x h xq⟩⟩⟩
    have := (Finset.card_le_card incl).trans bound
    have := size S (inside hs)
    omega
  have free (S) (hs : S∈R) : ((S\P S)\Q z).card≤k-1 := by
    obtain ⟨x,hx⟩ := paid S hs
    obtain ⟨q,m⟩ := Finset.mem_inter.mp hx
    have lt := Finset.card_lt_card (show (S\P S)\Q z ⊂ S\P S from
      ⟨Finset.sdiff_subset,fun h => (Finset.mem_sdiff.mp (h m)).2 q⟩)
    have := few S (inside hs)
    omega
  obtain ⟨V,hv⟩ := Finset.card_pos.mp (show 0<(C z).card by omega)
  have room := (large V (inc hv)).trans ((len V (inc hv)).trans (size V (inc hv)))
  have depth (y) : (R.filter (fun S => y∈P S)).card≤2*s := by
    let G := R.filter fun S => y∈P S
    have bound := hits G (Q z) (fun S => S\P S) (v:=1)
      (fun x _ => (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.filter_subset_filter _ inside))).trans (pair y x))
    have incl : G⊆G.filter (fun S => (Q z∩(S\P S)).Nonempty) :=
      fun S hs => Finset.mem_filter.mpr ⟨hs,paid S (Finset.mem_filter.mp hs).1⟩
    have lim : (Q z).card≤2*a := (line_card hz).trans stride
    exact (Finset.card_le_card incl).trans (bound.trans (by omega))
  have bound := tail R inside (Q z) (k-1) (2*s) free avoid depth
  refine ⟨t,?_⟩
  change R.card+reduction k*s≤_
  have h : 2*(2*(k-1)+1)+reduction k≤4*(k+1) := by unfold reduction; split <;> omega
  nlinarith only [bound,Nat.mul_le_mul_right s h]

#print axioms pivot
end JSP233.CosetWindow
