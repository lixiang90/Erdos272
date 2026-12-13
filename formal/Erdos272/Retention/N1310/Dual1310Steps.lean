module

public import Erdos272.Arithmetic.N1310.Dual1310Divisor
public import Erdos272.Retention.N1700.FocalTailSteps

@[expose] public section
namespace JSP233.Dual1310Window
open StarCompletion APGeometry APCount41 HarmonicAbel29 Dual1310Divisor
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def Saving (m : ℕ) (p : ℝ) : Prop :=
  ∃ D : Finset ℕ, (∀ d∈D, m<d ∧ d≤70 ∧ 2∣d) ∧ p≤∑ d∈D, (1:ℝ)/(d:ℝ)^2 ∧
    (∑ d∈D, (1:ℝ)/(d:ℝ))≤94/100

theorem Saving.old {m : ℕ} {p : ℝ} (s : Saving m p) : ExclusiveExterior.Saving m p := by
  obtain ⟨D,h,f,_⟩ := s
  exact ⟨D,h,f⟩

theorem eleven : Saving 11 (19/500) := by
  refine ⟨{12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70},by decide,?_⟩
  norm_num

theorem six : Saving 6 (1/20) := by
  exact ⟨{8,10,12,14,16,18,20,22,24,26},by decide,by norm_num⟩

theorem four : Saving 4 (7/100) := by
  exact ⟨{6,8,10,12,14,16,18},by decide,by norm_num⟩

theorem three {m : ℕ} (h : m≤3) : Saving m (3/25) := by
  refine ⟨{4,6,8,10,12},?_,by norm_num⟩
  intro d hd
  have ok : ∀ d∈({4,6,8,10,12} : Finset ℕ), 3<d ∧ d≤70 ∧ 2∣d := by decide
  exact ⟨h.trans_lt (ok d hd).1,(ok d hd).2⟩

def loss (p : ℝ) : ℝ := if p=0 then 0 else 94/100

def delta (a b d : ℕ) : ℝ := (((b/d:ℕ):ℝ)/d-((a/d:ℕ):ℝ)/d)

theorem floors {a b d : ℕ} (pd : 0<d) :
    |delta a b d-((b:ℝ)-a-1)*(1/(d:ℝ)^2)| ≤ 1/(d:ℝ) := by
  have pos : 0<(d:ℝ) := by exact_mod_cast pd
  have eq (n : ℕ) : ((n/d:ℕ):ℝ)*d≤n ∧ (n:ℝ)+1≤((n/d:ℕ):ℝ)*d+d := by
    exact_mod_cast (show n/d*d≤n ∧ n+1≤n/d*d+d by
      have h := Nat.div_add_mod n d
      rw [Nat.mul_comm] at h
      have := Nat.mod_lt n pd
      omega)
  rw [abs_le]
  unfold delta
  constructor <;> field_simp <;> linarith only [(eq a).1,(eq a).2,(eq b).1,(eq b).2]

/-- Use the same divisor window above step 11 for every density stage.
The intervening steps cost at most their reciprocal sum. -/
theorem short_window {a b m : ℕ} {z : ℝ} (spec : FocalExterior.Spec m z)
    (ab : a<b) (lo : 500≤b) (hi : b<1360) :
    total m b-total m a ≤ (129/200-z)*((b:ℝ)-a-1)+316/100-ExclusiveSquare.rebate z := by
  have ml : 1≤m ∧ m≤11 := by
    rcases spec with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have parts (n : ℕ) : total m n=(∑ d∈Finset.Icc (m+1) 11,((n/d:ℕ):ℝ)/d)+total 11 n := by
    have p : Finset.Icc (m+1) 1600=Finset.Icc (m+1) 11 ∪ Finset.Icc 12 1600 := by
      ext d; simp only [Finset.mem_Icc,Finset.mem_union];omega
    rw [total,p,Finset.sum_union (by rw [Finset.disjoint_left]; simp only [Finset.mem_Icc];omega)]
    rfl
  have h := Finset.sum_le_sum (s:=Finset.Icc (m+1) 11) (fun d hd =>
    (abs_le.mp (floors (a:=a) (b:=b) (show 0<d by have := (Finset.mem_Icc.mp hd).1;omega))).2)
  simp only [delta,Finset.sum_sub_distrib,←Finset.mul_sum] at h
  have head : (∑ d∈Finset.Icc (m+1) 11,(1:ℝ)/(d:ℝ)^2)=85758209/153679680-z := by
    have q := FocalExterior.Spec.sum (m:=11) (z:=85758209/153679680)
      (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩)))))
    have p : Finset.Icc 2 11=Finset.Icc 2 m ∪ Finset.Icc (m+1) 11 := by
      ext d; simp only [Finset.mem_Icc,Finset.mem_union];omega
    rw [p,Finset.sum_union (by rw [Finset.disjoint_left];simp only [Finset.mem_Icc];omega),spec.sum] at q
    linarith only [q]
  have harm : (∑ d∈Finset.Icc (m+1) 11,(1:ℝ)/(d:ℝ))≤202/100-ExclusiveSquare.rebate z := by
    rcases spec with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals norm_num [ExclusiveSquare.rebate,Finset.sum_Icc_succ_top]
  rw [head] at h
  rw [parts b,parts a]
  linarith only [h,harm,(window ab lo hi).2]

#print axioms short_window
end
end JSP233.Dual1310Window
