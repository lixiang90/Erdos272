module

public import Erdos272.Graded.N400.GradeCycle

@[expose] public section
namespace JSP233.GradeCycle
open StarCompletion GradeBridge RootModel291012
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

local macro "pay_bill" : tactic => `(tactic| (
  unfold bill
  iterate 14 (apply GradeSeed.chunk 20; · as_aux_lemma => decide +kernel)
  as_aux_lemma => decide +kernel))

/-- Eight length increases over the full finite interval. Only the
short integer tests in bill depend on the individual ground size. -/
theorem actual {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 400≤N) (hi : N<699) (g : Start N c L R F P T) (bad : B N<F.card) : False := by
  have base := GradeBridge.length lo hi g bad
  have h84 : Beyond N c 84 F := by
    intro S hs miss
    have h := base S hs miss
    unfold initial at h
    split at h <;> omega
  have h116 := step (m:=4) (o:=116) (j:=75) (e:=11258) lo hi g base h84
    [(640,1163,0,6437,0),(749,669,0,3434,0),(790,577,0,917,1577),(835,494,0,40,1494),
     (889,402,0,36,1402),(945,312,0,54,1312),(1000,222,1106,0,1222)]
    (by decide) (by pay_bill) (by as_aux_lemma => decide +kernel)
  have h160 := step (m:=4) (o:=160) (j:=74) (e:=8464) lo hi g base h116
    [(670,1058,0,6177,0),(780,602,0,3224,0),(829,506,0,832,1506),(880,418,0,227,1418),
     (935,329,0,101,1329),(1000,224,1101,0,1224)]
    (by decide) (by pay_bill) (by as_aux_lemma => decide +kernel)
  have h239 := step (m:=3) (o:=239) (j:=69) (e:=7658) lo hi g base h160
    [(695,929,0,4864,0),(785,578,0,2744,0),(820,509,0,753,1509),(860,439,0,575,1439),
     (905,369,0,281,1369),(965,256,857,125,1256),(1000,216,1216,0,1216)]
    (by decide) (by pay_bill) (by as_aux_lemma => decide +kernel)
  have h325 := step (m:=3) (o:=325) (j:=54) (e:=4014) lo hi g base h239
    [(715,864,0,4763,0),(805,537,0,2672,0),(855,454,0,746,1454),(909,363,0,521,1363),
     (1000,243,965,260,1243)]
    (by decide) (by pay_bill) (by as_aux_lemma => decide +kernel)
  have h410 := step (m:=2) (o:=410) (j:=50) (e:=2851) lo hi g base h325
    [(740,729,0,3354,0),(805,522,0,2152,0),(850,455,0,498,1455),(899,372,0,379,1372),
     (1000,234,1063,166,1234)]
    (by decide) (by pay_bill) (by as_aux_lemma => decide +kernel)
  have h466 := step (m:=1) (o:=466) (j:=50) (e:=3935) lo hi g base h410
    [(775,574,0,1734,0),(840,473,0,62,1455),(895,372,0,7,1364),(950,236,1058,8,1236),
     (1000,215,1215,34,1215)]
    (by decide) (by pay_bill) (by as_aux_lemma => decide +kernel)
  have h528 := step (m:=1) (o:=528) (j:=50) (e:=2188) lo hi g base h466
    [(750,616,0,1787,0),(804,536,0,91,1501),(855,438,0,6,1426),(900,360,0,6,1354),
     (1000,216,1216,22,1197)]
    (by decide) (by pay_bill) (by as_aux_lemma => decide +kernel)
  have h560 := step (m:=1) (o:=560) (j:=50) (e:=1631) lo hi g base h528
    [(715,693,0,1868,0),(800,553,0,6,1538),(875,406,0,1,1392),(980,221,1181,1,1209),
     (1000,215,1215,169,1215)]
    (by decide) (by pay_bill) (by as_aux_lemma => decide +kernel)
  exact bad.not_ge (GradeDense.upper lo (by omega) g.root_mem g.legal
    (fun S hs miss => by have := h560 S hs miss; omega))

end JSP233.GradeCycle
