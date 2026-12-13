module

public import Erdos272.Certificates.N1310.Dual1310Charge

@[expose] public section
namespace JSP233.Dual1310Window
open StarCompletion SourceBridge208 FirstSparseCut20258 PrivatePairExistence Density41
open scoped Classical BigOperators
set_option autoImplicit false

theorem flexible {N m v K : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (legal : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤1700)
    (lo : 2≤K) (kv : K≤v) (vm : v≤m) (cross : v<m → Cross N F c v) :
    Caps N F K (m+(v-1)*(v-1)) ∧
      ∀ {s} {V : Finset ℤ}, V∈F → 2≤V.card → V.card≤s → Caps N F K (m+s*(v-1)) := by
  have mem := (actual_sparse_membership.mp cut.omitter).1
  have sz := cut.size
  rcases vm.eq_or_lt with eq|lt
  · subst v
    constructor
    · rw [show m+(m-1)*(m-1)=m*(m-1)+1 by
        have h := congrArg (fun u => u*(m-1)) (show m-1+1=m by omega)
        simp only [Nat.add_mul,Nat.one_mul] at h
        omega]
      exact ordinary legal cut hi lo kv mem (by omega) sz.le
    · intro s V hV two small A sub k
      apply (ordinary legal cut hi lo kv hV two small A sub k).trans
      apply Nat.mul_le_mul_right
      omega
  have nt := Finset.card_pos.mp (show 0<T.card by omega)
  obtain ⟨y,hy⟩ := nt
  obtain ⟨P,hP,root,_,short⟩ := cross lt y (legal.1 T mem hy) (by rintro rfl; exact cut.misses hy)
  constructor
  · exact crossed legal cut hi lo kv vm (cross lt) hP ⟨c,root⟩
      (by rw [Finset.card_erase_of_mem root];omega)
  · intro s V hV two small
    exact crossed legal cut hi lo kv vm (cross lt) hV (Finset.card_pos.mp (by omega))
      ((Finset.card_le_card (Finset.erase_subset _ _)).trans small)

/-- The first endpoint controls the linear cost with a short transversal. -/
theorem linear_price {r v I K y b P : ℕ} (x : ℕ) (kv : K<v) (vr : v≤r)
    (low : I*P≤(r-1)*b*y) :
    (r+I*(v-1))*P+(r-1)*b*(x+(r-v)*y) ≤ (r+I*K)*P+(r-1)*b*(x+(r-1-K)*y) := by
  have h := Nat.mul_le_mul_left (v-1-K) low
  have eq : v-1=K+(v-1-K) := by omega
  have eq' : r-1-K=(v-1-K)+(r-v) := by omega
  rw [eq,eq']
  nlinarith only [h]

/-- The secant of the quadratic cost controls all longer transversals. -/
theorem square_price {r v K y b P : ℕ} (x : ℕ) (kv : K<v) (vr : v≤r)
    (high : (r-1)*b*y≤(r+K-1)*P) :
    (r+(v-1)*(v-1))*P+(r-1)*b*(x+(r-v)*y) ≤ (r+(r-1)*(r-1))*P+(r-1)*b*x := by
  have q : r+K-1≤(r-1)+(v-1) := by omega
  have h := Nat.mul_le_mul_left (r-v) (high.trans (Nat.mul_le_mul_right P q))
  have eq : (r-1)*(r-1)=(v-1)*(v-1)+(r-v)*((r-1)+(v-1)) := by
    have e : r-1=v-1+(r-v) := by omega
    rw [e]
    ring
  rw [eq]
  nlinarith only [h]

theorem surcharge {r b h X E D : ℕ} (pos : 1≤r)
    (all : E≤r*b) (first : D≤b ∨ X=h) :
    E*min h X+D*(h-min h X) ≤ b*h+(r-1)*b*X := by
  have split : r*b=b+(r-1)*b := by
    conv => lhs; arg 1; rw [←Nat.sub_add_cancel pos]
    rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
  have a := Nat.mul_le_mul_right (min h X) all
  have c : D*(h-min h X)≤b*(h-min h X) := by
    rcases first with u|rfl
    · exact Nat.mul_le_mul_right _ u
    simp
  have d := Nat.mul_le_mul_left ((r-1)*b) (min_le_right h X)
  rw [split,Nat.add_mul] at a
  rw [Nat.mul_sub b] at c
  have := Nat.mul_le_mul_left b (min_le_left h X)
  omega

#print axioms flexible
end JSP233.Dual1310Window
