module

public import Erdos272.Graded.N400.GradeSingle
import all Erdos272.Certificates.N750.SpanCredit

@[expose] public section
namespace JSP233.GradeTwice
open StarCompletion APGeometry APCount41 APClasses88404 SourceBridge208 FarCapacity112
open StrideWindow ConcentratedPopulation20258 FirstSparseCut20258 SpanWindow
open CoverWindow (zone)
open SpanArea (trim acceptable)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {n k a m : ℕ} {F A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ}
  {T : Finset ℤ} {c : ℤ}

def count (n a : ℕ) := (n-1)/a + (second n a 1 - (n-1)/a/2)
def fixed (n a m : ℕ) :=
  let D := (n-1)/a
  (∑ d∈Finset.Icc 1 D,allowance n a m d)+D/2*10

/-- Choose the cores once. Any subset of the ground containing the
marks can serve as the supply. Within it, reserve arbitrary sites that
cannot pay either a single mark or a mark at half the stride. -/
theorem collect (law : Legal (Ground n) F) (cut : Cut n F m c T) (inF : A⊆F)
    (big : 5≤a) (large : ∀ S∈A,a+1≤MaxAPSize S) (few : ∀ S∈A,Defect S≤1) :
    ∃ (C : ℕ → Finset (Finset ℤ)) (P : Finset ℤ → Finset ℤ),
      (∀ d∈Finset.Icc 1 ((n-1)/a),Line F a 1 d (C d) P) ∧
      ∀ (U : Finset ℤ) (I : ℕ → Finset ℤ),
        (∀ d∈Finset.Icc 1 ((n-1)/a),used n (C d) P⊆U) →
        (∀ d∈Finset.Icc 1 ((n-1)/a),I d⊆U) →
        (∀ d∈Finset.Icc 1 ((n-1)/a),Disjoint (used n (C d) P) (I d)) →
        (∀ d∈Finset.Icc 1 (((n-1)/a)/2),Disjoint (twice n (C d) P) (I (2*d))) →
        (∑ S∈A,Defect S)+(∑ d∈Finset.Icc 1 ((n-1)/a),(I d).card)≤
          U.card*count n a+fixed n a m := by
  have pos : 0<a := by omega
  classical
  have legal : Legal (Ground n) A := ⟨fun S hs => law.1 S (inF hs),fun S hs T ht => law.2 S (inF hs) T (inF ht)⟩
  obtain ⟨P,step,chosen⟩ := FarJoint112.exists_maximum_core_selection
    (F:=A) (fun S hs => Finset.card_pos.mp (by have := large S hs; have := maxAPSize_le_card S; omega))
  have card (S : Finset ℤ) (hs : S∈A) : (P S).card=MaxAPSize S := by
    have h := (chosen S hs).1
    exact le_antisymm (AP_card_le_max h.2.1 h.1) (Finset.sup_le (fun R hr =>
      h.2.2 R (Finset.mem_powerset.mp (Finset.mem_filter.mp hr).1) (Finset.mem_filter.mp hr).2))
  have remnant (S : Finset ℤ) (hs : S∈A) : (S\P S).card=Defect S := by
    rw [Finset.card_sdiff_of_subset (chosen S hs).1.1,card S hs]; rfl
  have len (S : Finset ℤ) (hs : S∈A) : a+1≤(P S).card := by
    rw [card S hs]
    exact large S hs
  let D := Finset.Icc 1 ((n-1)/a)
  have maps (S : Finset ℤ) (hs : S∈A) : step S∈D := by
    obtain ⟨p,ap⟩ := (chosen S hs).2
    have h := DoubleWindow.single (legal.1 S hs) (chosen S hs).1 (chosen S hs).2 (len S hs)
    have := ap.1
    exact Finset.mem_Icc.mpr ⟨by omega,(Nat.le_div_iff_mul_le pos).mpr (by omega)⟩
  let C := fun d => A.filter (fun S => step S=d)
  have lines (d) (hd : d∈D) : Line F a 1 d (C d) P := by
    have inc : C d⊆A := Finset.filter_subset _ _
    exact ⟨inc.trans inF,(fun S hs => (chosen S (inc hs)).1),
      (fun S hs => by rw [←(Finset.mem_filter.mp hs).2]; exact (chosen S (inc hs)).2),
      (fun S hs => len S (inc hs)),(fun S hs => (remnant S (inc hs)).le.trans (few S (inc hs)))⟩
  refine ⟨C,P,lines,?_⟩
  intro U I sx si free pair
  have cost (d) (hd : d∈Finset.Icc 1 (((n-1)/a)/2)) :
      (twice n (C d) P∩used n (C (2*d)) P).card≤10 := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    apply clash law (lines d (Finset.mem_Icc.mpr ⟨lo,by omega⟩))
      (lines (2*d) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)) _ big
    apply Finset.disjoint_left.mpr
    intro S s t
    have := (Finset.mem_filter.mp s).2
    have := (Finset.mem_filter.mp t).2
    omega
  let X := fun d => used n (C d) P
  let Y := fun d => twice n (C d) P
  have sy (d) (hd : d∈D) : Y d⊆U := by
    intro x hx
    obtain ⟨gx,S,s,_⟩ := Finset.mem_filter.mp hx
    exact sx _ hd (Finset.mem_filter.mpr ⟨gx,⟨S,s⟩⟩)
  have gate {d} (hd : d∈D) : d*a<n := by
    have := (Nat.le_div_iff_mul_le pos).mp (Finset.mem_Icc.mp hd).2
    have := Nat.mul_pos (Finset.mem_Icc.mp hd).1 pos
    omega
  have paid := shift (n:=U.card) (D:=(n-1)/a) (E:=second n a 1)
    (fun d => (X d).card+(I d).card) (fun d => (Y d).card) (fun _ => 10) (by
      intro d hd
      rw [←Finset.card_union_of_disjoint (free d hd)]
      exact Finset.card_le_card (Finset.union_subset (sx d hd) (si d hd))) (by
      intro d hd
      refine ⟨Finset.card_le_card (sy d hd), fun h => Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem ?_)⟩
      exact fun _ hx => h.not_ge (secondUse law (lines d hd) (Finset.mem_Icc.mp hd).1 (gate hd)
        (by omega) hx).1) (by
      intro d hd
      obtain ⟨l,r⟩ := Finset.mem_Icc.mp hd
      have h : d∈D := Finset.mem_Icc.mpr ⟨l,by omega⟩
      have u : 2*d∈D := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      have mix := Finset.card_le_card (Finset.union_subset (Finset.union_subset (sy d h) (sx (2*d) u)) (si (2*d) u))
      change ((Y d∪X (2*d))∪I (2*d)).card≤U.card at mix
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨pair d hd,free _ u⟩)] at mix
      change (Y d∪X (2*d)).card+(I (2*d)).card≤U.card at mix
      have := Finset.card_union_add_card_inter (Y d) (X (2*d))
      have fee : (Y d∩X (2*d)).card≤10 := cost d hd
      omega)
  have sum (d) (hd : d∈D) :
      (∑ S∈C d,Defect S)≤(used n (C d) P).card+(twice n (C d) P).card+
        allowance n a m d := by
    have lim := (Nat.le_div_iff_mul_le pos).mp (Finset.mem_Icc.mp hd).2
    have fits : d*a<n := by
      have := Nat.mul_pos (Finset.mem_Icc.mp hd).1 pos
      omega
    have inc : C d⊆A := Finset.filter_subset _ _
    rw [Finset.sum_congr rfl (fun S hs => (remnant S (inc hs)).symm)]
    exact single law cut (lines d hd) (Finset.mem_Icc.mp hd).1 fits pos
  have z := Finset.sum_le_sum sum
  rw [Finset.sum_add_distrib,Finset.sum_fiberwise_of_maps_to maps Defect] at z
  unfold D at z
  rw [Finset.sum_add_distrib] at z
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at paid
  dsimp only [X,Y] at paid
  dsimp only [count,fixed]
  rw [Nat.mul_add U.card]
  omega

def charge (n a k r w : ℕ) := price n ((100+r)*w) a (radius n a k)

theorem linearized {z r v : ℕ} (law : Legal (Ground n) F) (w : ℕ)
    (fee : 100*z+(100+r)*(∑ x∈Ground n,denied n a k (zone F x).card)
      ≤ (100+r)*(n*((n-1)/a))+v) :
    100*(w*z)+charge n a k r w*(StepAP F 1).card≤w*v+base n ((100+r)*w) a (radius n a k) := by
  have h := linear law ((100+r)*w) a (radius n a k) (cutoff n a k)
    (by unfold radius; split <;> omega) (by
      unfold radius cutoff
      by_cases t : upgrade n a k
      · simpa only [ite_eq_left t] using (show acceptable n (share n a (a-k-1)) ((k+2)*((n-1)/a)) from t)
      · simp [t,acceptable])
  unfold charge
  unfold denied at fee
  linarith only [h,Nat.mul_le_mul_left w fee]

def extra (n a m : ℕ) :=
  let D := (n-1)/a
  let E := second n a 1
  fixed n a m+n*(E-D/2)

def budget (n a m w : ℕ) := w*(100*extra n a m)+base n (100*w) a (radius n a 1)

theorem solo (law : Legal (Ground n) F) (cut : Cut n F m c T) (inF : A⊆F)
    (big : 5≤a) (large : ∀ S∈A,a+1≤MaxAPSize S) (few : ∀ S∈A,Defect S≤1) (w : ℕ) :
    100*(w*(∑ S∈A,Defect S))+
      charge n a 1 0 w*(StepAP F 1).card≤budget n a m w := by
  have pos : 0<a := by omega
  apply linearized (v:=100*extra n a m) law
  obtain ⟨C,P,lines,cap⟩ := collect law cut inF big large few
  have gate (d) (hd : d∈Finset.Icc 1 ((n-1)/a)) : d*a<n := by
    have := (Nat.le_div_iff_mul_le pos).mp (Finset.mem_Icc.mp hd).2
    have := Nat.mul_pos (Finset.mem_Icc.mp hd).1 pos
    omega
  have paid := cap (Ground n) (barrier F n a 1) (fun _ _ => Finset.filter_subset ..)
    (fun _ _ => Finset.filter_subset ..)
    (fun d hd => vacant law (lines d hd) (Finset.mem_Icc.mp hd).1 (gate d hd)) (by
      intro d hd
      obtain ⟨l,r⟩ := Finset.mem_Icc.mp hd
      have h : d∈Finset.Icc 1 ((n-1)/a) := Finset.mem_Icc.mpr ⟨l,by omega⟩
      exact Finset.disjoint_left.mpr (fun _ hx => (secondUse law (lines _ h) l (gate d h) big hx).2))
  rw [ground_card,denial] at paid
  dsimp only [count] at paid
  rw [Nat.mul_add n] at paid
  dsimp only [extra]
  omega

end JSP233.GradeTwice
