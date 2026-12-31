module

public import Erdos272.Graded.N400.GradeColumn
import all Erdos272.Graded.N400.GradeColumn

@[expose] public section
namespace JSP233.GradeChart
open StaircaseGeometry StaircaseCertificate StaircaseSupply StaircaseTailBridge29
open CoprimeDensity52 TotientRows208 ClippedLoss LocalizedMiddle208 MiddleJoint51
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {C : Finset (ℕ×ℕ)} {h w k : ℕ}

def cells (h w : ℕ) := (Finset.range (h+1) ×ˢ Finset.range w).filter Valid

/-- Count the valid cells of heights 0 through h in w columns. -/
def slots (h w : ℕ) :=
  (h+1)*w-((if 0<w then min (h+1) 3 else 0)+
    (if 1<w then min (h+1) 2 else 0)+(if 2<w then 1 else 0))

theorem count (h w : ℕ) : (cells h w).card=slots h w := by
  have eq : (cells h w).card=∑ j∈Finset.range w,(h+1-(3-j)) := by
    rw [cells,Finset.card_filter,Finset.sum_product,Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [←Finset.card_filter,show (Finset.range (h+1)).filter (fun i => Valid (i,j))=
        Finset.Ico (3-j) (h+1) by
      apply Finset.ext
      intro i
      rw [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
      change (i < h+1 ∧ 3 ≤ i + j) ↔ 3-j ≤ i ∧ i < h+1
      omega,Nat.card_Ico]
  rw [eq]
  clear eq
  induction w with
  | zero => simp [slots]
  | succ w ih =>
    rw [Finset.sum_range_succ,ih]
    unfold slots
    rw [Nat.mul_succ]
    have few := Nat.mul_le_mul_left (h+1) (show min w 3≤w from min_le_left _ _)
    rcases w with _|(_|(_|w))
    · simp; omega
    · simp; omega
    · simp; omega
    · rw [min_eq_right (by omega : 3≤w+1+1+1)] at few
      split_ifs <;> omega

private theorem member {p : ℕ×ℕ} :
    p∈cells h w ↔ p.1≤h ∧ p.2<w ∧ Valid p := by
  simp only [cells,Finset.mem_filter,Finset.mem_product,Finset.mem_range,Nat.lt_succ_iff,and_assoc]

/-- The whole strip below a point of maximum height lies in the
completed diagram. Include height zero, and remove the invalid cells
only in the columns where they actually occur. -/
theorem skipped (ne : C.Nonempty) (valid : ∀p∈C,Valid p) (long : ∀p∈C,k≤p.2) :
    C.card+slots (Height C) k≤(ValidDown C).card ∧
    C.card+slots (Height C) k≤slots (Height C) (Width C+1) := by
  let A := cells (Height C) k
  have dis : Disjoint C A := Finset.disjoint_left.mpr fun p hp h =>
    (member.mp h).2.1.not_ge (long p hp)
  rw [←count,←count,←Finset.card_union_of_disjoint dis]
  obtain ⟨p,hp,eq⟩ := Finset.exists_mem_eq_sup C ne Prod.fst
  have low : k≤Width C := (long p hp).trans (Finset.le_sup (f:=Prod.snd) hp)
  constructor
  · apply Finset.card_le_card
    refine Finset.union_subset (subset_validDown valid) ?_
    intro q hq
    obtain ⟨l,r,v⟩ := member.mp hq
    exact Finset.mem_filter.mpr ⟨(mem_down C q).mpr ⟨p,hp,l.trans_eq eq,
      r.le.trans (long p hp)⟩,v⟩
  apply Finset.card_le_card
  refine Finset.union_subset (fun q hq => member.mpr
    ⟨Finset.le_sup (f:=Prod.fst) hq,Nat.lt_succ_of_le (Finset.le_sup (f:=Prod.snd) hq),valid q hq⟩) ?_
  intro q hq
  obtain ⟨l,r,v⟩ := member.mp hq
  exact member.mpr ⟨l,r.trans_le (Nat.le_succ_of_le low),v⟩

def price (h w : ℕ) := phi h+phi w+(coprimeRectangle w h).card

def fits (t u v k h w : ℕ) : Prop :=
    1000*(h*w+h+w)+t*slots h (w+1) ≤
      1000*price h w+(1000+t)*slots h k+u*h+v

theorem charge {t u v : ℕ} (ne : C.Nonempty) (valid : ∀p∈C,Valid p)
    (long : ∀p∈C,k≤p.2) (ok : fits t u v k (Height C) (Width C)) :
    (1000+t)*C.card ≤ 1000*(PrimitivePool (Family C)).card+u*Height C+v := by
  obtain ⟨left,right⟩ := skipped ne valid long
  have a := Nat.mul_le_mul_left 1000 (GradeColumn.complete_count ne)
  have b := Nat.mul_le_mul_left 1000 left
  have d := Nat.mul_le_mul_left t right
  unfold fits price at ok
  simp only [Nat.mul_add,Nat.add_mul] at a b d ok ⊢
  omega

end JSP233.GradeChart
