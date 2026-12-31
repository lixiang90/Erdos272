module

public import Erdos272.Graded.N339.GradeStretchBill
public import Erdos272.Graded.N365.GradeBelowWindow

@[expose] public section
namespace JSP233.GradeRing
open StarCompletion GradeBelow
open GradeRange (chunk)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {n m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

private theorem price_band {a b l E h : ℕ}
    (_test : rate l E h) (lo : a≤n) (hi : n≤b) (other : l=26 → n≠295)
    (ok : (List.range' a (b+1-a)).all (fun i =>
      decide (l=26 ∧ i=295) || enough i l E h h l 4 l 0)=true) :
    enough n l E h h l 4 l 0=true := by
  have check := List.all_eq_true.mp ok n (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  simpa [show ¬(l=26 ∧ n=295) by omega] using check

/-- The previous endpoint bounds leave only six cuts above 22.
The price and the core radius are fixed across each of these bands. -/
theorem large (lo : 290≤n) (hi : n≤364) (law : Legal (Ground n) F)
    (bad : B n<F.card) (rem : Remains n m) (cut : First n F m c T)
    (big : 23≤m) : n=295 ∧ m=26 := by
  by_contra no
  unfold Remains topSize at rem
  have values : m=23 ∨ m=24 ∨ m=25 ∨ m=26 ∨ m=27 ∨ m=30 := by omega
  have bound : (25≤m → 294≤n) ∧ (27≤m → 310≤n) ∧ (30≤m → 339≤n) := by
    split_ifs at rem <;> omega
  rcases values with rfl|rfl|rfl|rfl|rfl|rfl
  · have q : rate 23 10 220 := by decide +kernel
    apply high lo (by omega) law bad cut (by decide) (by decide) q
    apply price_band (a:=290) (b:=307) q (by omega) (by omega) (by omega)
    iterate 2 (apply chunk 6; · as_aux_lemma => decide +kernel)
    decide +kernel
  · have q : rate 24 10 235 := by decide +kernel
    apply high lo (by omega) law bad cut (by decide) (by decide) q
    apply price_band (a:=290) (b:=313) q (by omega) (by omega) (by omega)
    iterate 3 (apply chunk 6; · as_aux_lemma => decide +kernel)
    decide +kernel
  · have q : rate 25 6 245 := by decide +kernel
    apply high lo (by omega) law bad cut (by decide) (by decide) q
    apply price_band (a:=294) (b:=303) q (by omega) (by omega) (by omega)
    iterate 1 (apply chunk 6; · as_aux_lemma => decide +kernel)
    decide +kernel
  · have q : rate 26 4 244 := by decide +kernel
    apply high lo (by omega) law bad cut (by decide) (by decide) q
    apply price_band (a:=294) (b:=313) q (by omega) (by omega) (by omega)
    iterate 3 (apply chunk 6; · as_aux_lemma => decide +kernel)
    decide +kernel
  · have q : rate 27 4 258 := by decide +kernel
    apply high lo (by omega) law bad cut (by decide) (by decide) q
    apply price_band (a:=310) (b:=321) q (by omega) (by omega) (by omega)
    iterate 1 (apply chunk 6; · as_aux_lemma => decide +kernel)
    decide +kernel
  · have q : rate 30 3 282 := by decide +kernel
    apply high lo (by omega) law bad cut (by decide) (by decide) q
    apply price_band (a:=339) (b:=346) q (by omega) (by omega) (by omega)
    iterate 1 (apply chunk 6; · as_aux_lemma => decide +kernel)
    decide +kernel

end JSP233.GradeRing
