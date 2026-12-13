module

public import Erdos272.Counting.N1800.CosetPivot

@[expose] public section
namespace JSP233.DescentCoset
open CosetWindow
open StarCompletion APGeometry APCount41 MarkedPairCount20258
open scoped Classical BigOperators
set_option autoImplicit false

def reward (a k top : ℕ) :=
  if (2*k-1)*(2*a-min k (a/2))≤2*k*top then 2*k+4 else reduction k

/-- In one residue class all long cores have a common point. At a
given exterior site, only one of them can be marked. -/
theorem residues {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ} {n a d : ℕ}
    (pos : 0<d) (stride : (n-1)/d+1≤2*a)
    (sub : ∀ S∈A,P S⊆Ground n)
    (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S)) (large : ∀ S∈A,a+1≤(P S).card)
    (pair : ∀ t x,((A.filter (fun S => t∈P S)).filter (fun S => x∈S\P S)).card≤1)
    (x : ℤ) : (A.filter (fun S => x∈S\P S)).card≤d := by
  classical
  let F := A.filter fun S => x∈S\P S
  have hit {S} (hs : S∈F) : Low (P S)∈P S :=
    (low_spec (Finset.card_pos.mp (show 0<(P S).card by
      have := large S (Finset.mem_filter.mp hs).1; omega))).1
  have inc {S} (hs : S∈F) (z) (h : (d:ℤ)∣Low (P S)-z) : P S⊆line n d z := by
    have ha := (Finset.mem_filter.mp hs).1
    obtain ⟨p,ap⟩ := step S ha
    intro w hw
    exact Finset.mem_filter.mpr ⟨sub S ha hw, by
      rw [show w-z=w-Low (P S)+(Low (P S)-z) by omega]
      exact dvd_add (apAt_dvd_sub ap (hit hs) hw) h⟩
  have le : F.card≤(Finset.Ico (0:ℤ) d).card := by
    apply Finset.card_le_card_of_injOn (fun S => Low (P S) % (d:ℤ))
    · intro S _
      exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
    intro S hs T ht eq
    have data : {S,T}⊆A := Finset.insert_subset_iff.mpr
      ⟨(Finset.mem_filter.mp hs).1,Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp ht).1⟩
    have all (R) (hr : R∈({S,T}:Finset _)) : P R⊆line n d (Low (P S)) := by
      rcases Finset.mem_insert.mp hr with rfl|h
      · exact inc hs _ (by simp)
      rw [Finset.mem_singleton.mp h]
      exact inc ht _ (Int.modEq_iff_dvd.mp eq)
    have first := sub S (Finset.mem_filter.mp hs).1 (hit hs)
    obtain ⟨t,through⟩ := common (fun R hr => step R (data hr)) (fun R hr => large R (data hr))
      ((line_card first).trans stride) all
    have keep {R} (h : R∈F) (hr : R∈({S,T}:Finset _)) :
        R∈(A.filter (fun U => t∈P U)).filter (fun U => x∈U\P U) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨data hr,through R hr⟩,(Finset.mem_filter.mp h).2⟩
    exact Finset.card_le_one.mp (pair t x) S (keep hs (by simp)) T (keep ht (by simp))
  simpa [F] using le

/-- For short residue classes, each class has a common core point.
If a large class occurs, every survivor must spend a mark on that class. -/
theorem pivot {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ} {n a k d s u top : ℕ}
    (wide : (n-1)/d+1≤2*a-min k (a/2)) (fit : s=min top ((n-1)/d+1+k)) (positive : 0<k)
    (sub : ∀ S∈A,P S⊆Ground n)
    (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S)) (large : ∀ S∈A,a+1≤(P S).card)
    (meet : ∀ S∈A,∀ T∈A,(S∩T).Nonempty)
    (size : ∀ S∈A,S.card≤s) (len : ∀ S∈A,(P S).card≤S.card)
    (few : ∀ S∈A,(S\P S).card≤k)
    (pair : ∀ t x,((A.filter (fun S => t∈P S)).filter (fun S => x∈S\P S)).card≤1)
    (outer : ∀ x,(A.filter (fun S => x∈S\P S)).card≤u) :
    ∃ t,(A.filter (fun S => t∉P S)).card + reward a k top*s ≤ 2*(k+1)*(2*s)+k*u := by
  classical
  have stride : (n-1)/d+1≤2*a := by omega
  by_cases can : (2*k-1)*(2*a-min k (a/2))≤2*k*top
  swap
  · simpa only [reward,ite_eq_right can] using CosetWindow.pivot stride positive sub step large meet size len few pair outer
  rw [reward,ite_eq_left can]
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
  · rcases A.eq_empty_or_nonempty with empty|ne
    · subst A
      refine ⟨0,?_⟩
      simp only [Finset.filter_empty,Finset.card_empty]
      nlinarith only [Nat.zero_le (k*s),Nat.zero_le (k*u)]
    obtain ⟨S,hs⟩ := ne
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<(P S).card by have := large S hs; omega)
    let H := fun t => A.filter fun S => t∈P S
    obtain ⟨t,ht,best⟩ := Finset.exists_max_image (Ground n) (fun t => (H t).card) ⟨z,sub S hs hz⟩
    have depth (x) : (H x).card≤(H t).card := by
      by_cases valid : x∈Ground n
      · exact best _ valid
      have empty : H x=∅ := Finset.eq_empty_of_forall_notMem fun T hm =>
        valid (sub T (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2)
      simp [empty]
    have limit : (H t).card≤s := by
      apply (Finset.card_le_card (show H t⊆C t from fun T hm =>
        through (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2)).trans
      exact le_of_not_gt (fun gt => heavy ⟨t,ht,gt⟩)
    have bound := tail A (Finset.Subset.refl _) ∅ k (H t).card
      (fun S hs => by simpa using few S hs) (by simp) depth
    have parts : (H t).card+(A.filter fun S => t∉P S).card=A.card :=
      Finset.card_filter_add_card_filter_not (s:=A) _
    refine ⟨t,?_⟩
    nlinarith only [parts,bound,Nat.mul_le_mul_left k limit]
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
  have depth (y) : (R.filter (fun S => y∈P S)).card≤(n-1)/d+1 := by
    let G := R.filter fun S => y∈P S
    have bound := hits G (Q z) (fun S => S\P S) (v:=1)
      (fun x _ => (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.filter_subset_filter _ inside))).trans (pair y x))
    have incl : G⊆G.filter (fun S => (Q z∩(S\P S)).Nonempty) :=
      fun S hs => Finset.mem_filter.mpr ⟨hs,paid S (Finset.mem_filter.mp hs).1⟩
    exact (Finset.card_le_card incl).trans (bound.trans (by rw [Nat.mul_one]; exact line_card hz))
  have bound := tail R inside (Q z) (k-1) ((n-1)/d+1) free avoid depth
  have short : (2*(k-1)+1)*((n-1)/d+1)≤2*k*s := by
    rw [show 2*(k-1)+1=2*k-1 by omega,fit]
    rcases min_choice top ((n-1)/d+1+k) with h|h <;> rw [h]
    · exact (Nat.mul_le_mul_left _ wide).trans can
    · exact Nat.mul_le_mul (by omega) (by omega)
  refine ⟨t,?_⟩
  change R.card+(2*k+4)*s≤_
  linarith only [bound,short]


#print axioms pivot
end JSP233.DescentCoset
