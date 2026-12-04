module

public import Erdos272.Counting.N18863.IntersectionDebit
public import Erdos272.Certificates.N18979.ClusterWindow

@[expose] public section
namespace JSP233.OverlapWindow
open ClusterWindow PopulationRanges20258 PopulationBands20258 PopulationTariff20258
open WindowCertificate (charge)
set_option autoImplicit false

def ends (m L : ℕ) : Test → Prop
  | .marks l k _ _ => k+2≤l
  | .overlap v a h b => 1≤h ∧ h≤a ∧ 2≤a ∧ h≤b ∧ b≤v ∧
      h*m+(v-h)*(v-h)≤L ∧ b*m+(v-b)*(v-b)≤L

instance (m L : ℕ) (t : Test) : Decidable (ends m L t) := by cases t <;> unfold ends <;> infer_instance

private theorem valid {m L : ℕ} {t : Test} (ok : ends m L t) : t.Valid m L := by
  cases t with
  | marks => exact ok
  | overlap v a h b =>
    obtain ⟨pos,mid,two,_,top,left,right⟩ := ok
    refine ⟨pos,mid,two,fun j => ?_⟩
    exact IntersectionDebit.convex (Nat.le_add_right ..) (by have := j.isLt; omega) top left right

/-- These inequalities are independent of the ground size. -/
def shared (m L : ℕ) (r : Row) : Prop :=
  let p := r.tariff.source.plan
  0<p.scale ∧ (∀ t∈p.table,ends m L t.1) ∧ (if r.packed then RootedLayer.Gate m p.minimum L else True)

def price (m a b L : ℕ) (r : Row) : Prop :=
  let q := r.tariff.source
  let z := block a b m m L 0 r.price
  let d := z.length+1
  let h := q.plan.head
  if r.packed then AffineWindow.Valid z L r.upper d h (charge b q+(h-UniformNumeric84364.value d)*
    (RootedLayer.copies m q.plan.minimum*(2*b)))
  else AffineWindow.Valid z L r.upper q.plan.minimum h (charge b q)

instance (m L : ℕ) (r : Row) : Decidable (shared m L r) := by unfold shared; infer_instance
instance (m a b L : ℕ) (r : Row) : Decidable (price m a b L r) := by unfold price; infer_instance

private theorem row {m a b L : ℕ} {r : Row} (s : shared m L r) (p : price m a b L r) :
    r.OK m a b L := by
  obtain ⟨scale,tests,gate⟩ := s
  refine ⟨scale,fun t ht => valid (tests t ht),?_⟩
  unfold price at p
  dsimp only at p gate ⊢
  by_cases usePack : r.packed=true
  · rw [ite_eq_left usePack] at p gate ⊢
    exact ⟨gate,p⟩
  · rw [ite_eq_right usePack] at p ⊢
    exact p

def steps (f : ℕ → Row → Bool) (done : ℕ → Bool) : ℕ → List Row → Bool
  | L, [] => done L
  | L, r::rs => f L r && steps f done r.upper rs

/-- Combine the ground-independent tests with the prices up to any chosen population bound. -/
theorem covered_of_steps {m a b stop : ℕ} (rs : List Row) (L : ℕ)
    (same : steps (fun l r => decide (shared m l r)) (fun _ => true) L rs=true)
    (localPrice : steps (fun l r => decide (price m a b l r)) (fun l => decide (l=stop)) L rs=true) :
    covered m a b stop L rs=true := by
  induction rs generalizing L with
  | nil => exact localPrice
  | cons r rs ih =>
    simp only [steps,Bool.and_eq_true,decide_eq_true_eq] at same localPrice
    simp only [covered,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨row same.1 localPrice.1,ih _ same.2 localPrice.2⟩

/-- Check the same population chain on successive affine ground intervals. -/
def prices (m b : ℕ) (rs : List Row) : ℕ → List ℕ → Bool
  | a, [] => decide (b<a)
  | a, h::hs => decide (m+1≤a) &&
      steps (fun l r => decide (price m a h l r)) (fun l => decide (l=(m-1)*m+1)) 0 rs &&
      prices m b rs (h+1) hs

theorem certify {m a b : ℕ} (two : 2≤m) (rs : List Row) (hs : List ℕ)
    (common : steps (fun l r => decide (shared m l r)) (fun _ => true) 0 rs=true)
    (ok : prices m b rs a hs=true) : Win m a b := by
  induction hs generalizing a with
  | nil =>
    have empty : b<a := of_decide_eq_true ok
    intro N F c T lo hi
    omega
  | cons h hs ih =>
    simp only [prices,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact join_ground (strip two ok.1.1 rs (covered_of_steps rs 0 common ok.1.2)) (ih ok.2)

end JSP233.OverlapWindow
