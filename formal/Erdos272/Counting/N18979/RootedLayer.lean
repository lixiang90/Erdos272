module

public import Erdos272.Counting.N18979.PetalPacking
public import Erdos272.Global.N20258.FirstSparseCut20258

@[expose] public section
namespace JSP233.RootedLayer
open StarCompletion PrivatePairExistence Density41 FirstSparseCut20258
open scoped Classical
set_option autoImplicit false

def score (m v i : ℕ) := i*m+(v-i)*(v-i)
def half (v : ℕ) := (v-1)/2+1
def Gate (m s L : ℕ) : Prop :=
  let v := s-1
  3≤v ∧ score m v 2≤L ∧ score m v (half v)≤L

instance (m s L : ℕ) : Decidable (Gate m s L) := by unfold Gate; infer_instance

/-- A convex intersection cost needs only its two endpoints. -/
private theorem between {m v i k L : ℕ} (lo : 2 ≤ i) (hi : i ≤ k) (top : k ≤ v)
    (left : score m v 2≤L) (right : score m v k≤L) : score m v i≤L := by
  unfold score at *
  zify [show 2≤v by omega, show i≤v by omega, top] at left right ⊢
  by_cases slope : (2:ℤ)+i-2*v+m≤0
  · nlinarith only [left,mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ (i:ℤ)-2 by omega) slope]
  · nlinarith only [right,mul_nonneg (show (0:ℤ)≤(k:ℤ)-i by omega)
      (show (0:ℤ)≤(k:ℤ)+i-2*v+m by omega)]

/-- The lower population bound rules out a middle-sized intersection. -/
private theorem forbidden {N m v L : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T P Q : Finset ℤ}
    (two : 2≤N) (room : m+1≤N) (legal : Legal (Ground N) F) (cut : Cut N F m c T)
    (many : L*(N-2)<(CrookedMembers F).card) (p : P∈F) (q : Q∈F)
    (pn : P.Nonempty) (qn : Q.Nonempty) (ps : P.card≤v) (qs : Q.card≤v) :
    ¬ score m v (P∩Q).card≤L := by
  intro cheap
  have a := Finset.card_sdiff_add_card_inter P Q
  have b := Finset.card_sdiff_add_card_inter Q P
  rw [Finset.inter_comm Q P] at b
  have prod := Nat.mul_le_mul (show (P\Q).card≤v-(P∩Q).card by omega)
    (show (Q\P).card≤v-(P∩Q).card by omega)
  have cap := TwoTransversals20258.actual_two two room legal p pn q qn cut.crooked
  apply (not_le_of_gt many)
  apply cap.trans
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le (m*(N-2)) (m.choose 2)))
    (Nat.mul_le_mul_right (N-2) prod)).trans
  simpa only [score,Nat.add_mul,Nat.mul_assoc] using Nat.mul_le_mul_right (N-2) cheap

/-- Charge all short crooked members to the ground once, across all sizes. -/
private theorem rooted {N m s L : ℕ} {F A : Finset (Finset ℤ)} {c u : ℤ} {T : Finset ℤ}
    (two : 2≤N) (room : m+1≤N) (legal : Legal (Ground N) F) (cut : Cut N F m c T)
    (many : L*(N-2)<(CrookedMembers F).card) (gate : Gate m s L) (sub : A⊆CrookedMembers F)
    (short : ∀ S∈A,S.card<s) (root : ∀ S∈A,u∈S) : A.card≤2*N := by
  classical
  obtain ⟨vpos,left,right⟩ := gate
  let v := s-1
  let k := half v
  have ks : k≤v := by dsimp [k,half,v]; omega
  have pos : 0<k := by dsimp [k,half]; omega
  have mem {S : Finset ℤ} (hs : S∈A) : S∈F := (Finset.mem_filter.mp (sub hs)).1
  have petals (S : Finset ℤ) (hs : S∈A) : (S.erase u).Nonempty := by
    by_contra h
    have single := Finset.insert_erase (root S hs)
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at single
    exact (Finset.mem_filter.mp (sub hs)).2 (single ▸ singleton_isAP u)
  have small (S : Finset ℤ) (hs : S∈A) : (S.erase u).card<2*k := by
    rw [Finset.card_erase_of_mem (root S hs)]
    have sz := short S hs
    dsimp [k,half,v]
    omega
  have gap (P : Finset ℤ) (p : P∈A) (Q : Finset ℤ) (q : Q∈A)
      (hit : (P.erase u ∩ Q.erase u).Nonempty) : k≤(P.erase u ∩ Q.erase u).card := by
    have eqn : (P.erase u ∩ Q.erase u).card=(P∩Q).card-1 := by
      rw [Finset.inter_erase,Finset.erase_inter,Finset.erase_idem,
        Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨root P p,root Q q⟩)]
    have hp := Finset.card_pos.mpr hit
    by_contra hn
    have lt : (P.erase u ∩ Q.erase u).card<k := Nat.lt_of_not_ge hn
    have cp : P.card≤v := Nat.le_sub_one_of_lt (short P p)
    have cq : Q.card≤v := Nat.le_sub_one_of_lt (short Q q)
    exact forbidden two room legal cut many (mem p) (mem q) ⟨u,root P p⟩ ⟨u,root Q q⟩ cp cq
      (between (i := (P∩Q).card) (by omega) (by omega) ks left right)
  have pack := PetalPacking.bound legal sub pos root petals small gap
  have support : A.biUnion (fun S => S.erase u) ⊆ Ground N := by
    intro x hx
    obtain ⟨S,hs,hx⟩ := Finset.mem_biUnion.mp hx
    exact legal.1 S (mem hs) (Finset.mem_erase.mp hx).2
  exact pack.trans (Nat.mul_le_mul_left _ ((Finset.card_le_card support).trans_eq (ground_card N)))

def copies (m s : ℕ) := if s≤m then 1 else m

/-- Up to the first cut all short members have the same root. Beyond the cut,
the m points of its omitter supply at most m rooted covers. -/
theorem count {N m s L : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (two : 2≤N) (pos : 0<m) (room : m+1≤N) (legal : Legal (Ground N) F) (cut : Cut N F m c T)
    (many : L*(N-2)<(CrookedMembers F).card) (gate : Gate m s L) (sub : A⊆CrookedMembers F)
    (short : ∀ S∈A,S.card<s) : A.card≤copies m s*(2*N) := by
  classical
  by_cases sm : s≤m
  · rw [copies,ite_eq_left sm,one_mul]
    apply rooted two room legal cut many gate sub short (u:=c)
    intro S hs
    by_contra miss
    have len := short S hs
    have sp := cut.sparse
    have := cut.minimum S (actual_sparse_membership.mpr ⟨(Finset.mem_filter.mp (sub hs)).1,
      (Finset.mem_filter.mp (sub hs)).2,by omega⟩) miss
    omega
  · let layer := fun x : ℤ => A.filter (fun S => x∈S)
    have cover : A⊆T.biUnion layer := by
      intro S hs
      have hit : (T∩S).Nonempty := by
        by_cases eq : T=S
        · rw [←eq,Finset.inter_self]
          exact Finset.card_pos.mp (cut.size ▸ pos)
        · exact isAP_nonempty (legal.2 T (actual_sparse_membership.mp cut.omitter).1 S
            (Finset.mem_filter.mp (sub hs)).1 eq)
      obtain ⟨x,hx⟩ := hit
      obtain ⟨xt,xs⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_biUnion.mpr ⟨x,xt,Finset.mem_filter.mpr ⟨hs,xs⟩⟩
    calc
      A.card ≤ ∑ x∈T,(layer x).card := (Finset.card_le_card cover).trans Finset.card_biUnion_le
      _ ≤ ∑ _x∈T,2*N := Finset.sum_le_sum fun x _ =>
        rooted two room legal cut many gate ((Finset.filter_subset _ _).trans sub)
          (fun S hs => short S (Finset.mem_filter.mp hs).1) (fun _ hs => (Finset.mem_filter.mp hs).2)
      _ = copies m s*(2*N) := by simp [copies,sm,cut.size]

end JSP233.RootedLayer
