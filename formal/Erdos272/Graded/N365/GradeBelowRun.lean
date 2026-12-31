module

public import Erdos272.Graded.N365.GradeBelowCycle

@[expose] public section
namespace JSP233.GradeBelow
open StarCompletion PrivatePairExistence GradeCycle
open GradeRange (chunk)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

local macro "check_cost" : tactic => `(tactic| (
  iterate 5 (apply chunk 6; · as_aux_lemma => decide +kernel)
  as_aux_lemma => decide +kernel))

/-- The same length increases work for every ground size in this band. -/
theorem common {N : ℕ} {F : Finset (Finset ℤ)} {d : ℤ}
    (lo : 365≤N) (hi : N≤399) (hd : d∈Ground N) (law : Legal (Ground N) F)
    (bad : B N<F.card) (root : Shared F d (topSize N)) : False := by
  obtain ⟨H,c,L,R,P,T,_,card,g⟩ := prepare (by omega) hi hd law bad root
  have over : B N<H.card := by omega
  have h85 : Beyond N c 85 H := by
    intro S hs out
    have := not_lt.mp (mt (retained (by omega) hi g.start.legal over g.common S hs) out)
    omega
  have h89 := GradeBelow.advance (b:=365) (m:=4) (o:=89) (j:=75) (e:=15336) (by decide) lo hi g over h85
    [(512,1730,0,8613,0),(615,1030,0,4474,0),(640,910,0,3442,0),(655,870,0,326,0),
     (671,830,0,0,0),(686,790,0,0,0),(703,750,0,0,0),(721,710,0,0,1710),
     (744,650,0,0,1650),(771,610,0,0,1610),(802,550,0,0,1550),(837,470,0,0,1470),
     (878,410,0,0,1410),(916,350,0,35,1350),(952,290,0,10,1290),(1000,216,1216,5,1216)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h93 := GradeBelow.advance (b:=365) (m:=4) (o:=93) (j:=75) (e:=14982) (by decide) lo hi g over h89
    [(516,1730,0,8613,0),(620,1010,0,4474,0),(647,890,0,3924,0),(657,850,0,2038,0),
     (668,830,0,0,0),(677,790,0,0,0),(690,770,0,0,0),(702,730,0,0,1730),
     (721,710,0,0,1710),(744,650,0,0,1650),(771,610,0,0,1610),(802,550,0,0,1550),
     (838,470,0,0,1470),(880,410,0,0,1410),(916,350,0,46,1350),(953,290,0,20,1290),
     (1000,216,1216,15,1216)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h96 := GradeBelow.advance (b:=365) (m:=4) (o:=96) (j:=75) (e:=14552) (by decide) lo hi g over h93
    [(538,1570,0,7556,0),(634,970,0,4474,0),(659,850,0,3924,0),(668,830,0,0,0),
     (676,810,0,0,0),(689,770,0,0,1770),(705,730,0,0,1730),(729,690,0,0,1690),
     (760,630,0,0,1630),(793,570,0,0,1570),(836,490,0,0,1490),(881,410,0,0,1410),
     (919,330,0,0,1330),(955,290,0,68,1290),(1000,216,1216,35,1216)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h109 := GradeBelow.advance (b:=365) (m:=4) (o:=109) (j:=75) (e:=11309) (by decide) lo hi g over h96
    [(626,1230,0,6628,0),(732,710,0,3442,0),(782,610,0,326,1610),(843,490,0,15,1490),
     (905,370,0,0,1370),(963,290,0,140,1290),(1000,220,1220,105,0)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h130 := GradeBelow.advance (b:=365) (m:=4) (o:=130) (j:=75) (e:=10166) (by decide) lo hi g over h109
    [(631,1190,0,6628,0),(737,690,0,3442,0),(787,590,0,929,1590),(842,490,0,140,1490),
     (900,390,0,185,1390),(960,290,0,68,1290),(1000,220,1220,105,0)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h153 := GradeBelow.advance (b:=365) (m:=4) (o:=153) (j:=74) (e:=8517) (by decide) lo hi g over h130
    [(648,1130,0,6628,0),(761,650,0,3442,0),(821,530,0,814,1530),(877,430,0,250,1430),
     (938,330,0,220,1330),(1000,216,1216,52,1216)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h194 := GradeBelow.advance (b:=365) (m:=3) (o:=194) (j:=69) (e:=9196) (by decide) lo hi g over h153
    [(684,970,0,5100,0),(765,630,0,3020,0),(832,510,0,627,1510),(901,390,0,220,1390),
     (964,290,0,220,1290),(1000,230,1230,165,1230)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h255 := GradeBelow.advance (b:=365) (m:=3) (o:=255) (j:=60) (e:=6206) (by decide) lo hi g over h194
    [(697,930,0,5100,0),(791,570,0,2649,0),(853,470,0,929,1470),(910,370,0,326,1370),
     (1000,216,1216,20,1216)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h310 := GradeBelow.advance (b:=365) (m:=3) (o:=310) (j:=53) (e:=4089) (by decide) lo hi g over h255
    [(699,910,0,5100,0),(791,570,0,2649,0),(865,450,0,814,1450),(935,330,0,482,1330),
     (1000,216,1216,88,1216)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h368 := GradeBelow.advance (b:=365) (m:=2) (o:=368) (j:=50) (e:=3453) (by decide) lo hi g over h310
    [(749,730,0,3442,0),(835,510,0,714,1510),(909,370,0,550,1370),(1000,216,1216,175,1216)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h405 := GradeBelow.advance (b:=365) (m:=2) (o:=405) (j:=50) (e:=2720) (by decide) lo hi g over h368
    [(723,790,0,3442,0),(817,550,0,814,1550),(896,390,0,550,1390),(1000,216,1216,140,1216)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h440 := GradeBelow.advance (b:=365) (m:=1) (o:=440) (j:=50) (e:=4452) (by decide) lo hi g over h405
    [(775,590,0,1788,0),(869,430,0,52,1430),(935,310,0,20,1310),(1000,216,1216,46,1216)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h483 := GradeBelow.advance (b:=365) (m:=1) (o:=483) (j:=50) (e:=3059) (by decide) lo hi g over h440
    [(766,590,0,1788,0),(857,450,0,52,1450),(923,330,0,59,1330),(1000,216,1216,40,1216)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h525 := GradeBelow.advance (b:=365) (m:=1) (o:=525) (j:=50) (e:=2086) (by decide) lo hi g over h483
    [(720,710,0,2038,0),(806,550,0,150,1550),(887,390,0,15,1390),(1000,216,1216,20,1216)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h550 := GradeBelow.advance (b:=365) (m:=1) (o:=550) (j:=50) (e:=1816) (by decide) lo hi g over h525
    [(688,770,0,2038,0),(788,590,0,114,1590),(876,410,0,20,1410),(932,310,0,15,1310),
     (1000,215,1215,46,1215)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h568 := GradeBelow.advance (b:=365) (m:=1) (o:=568) (j:=50) (e:=1723) (by decide) lo hi g over h550
    [(634,930,0,2323,0),(734,710,0,35,1710),(823,510,0,52,1510),(896,370,0,10,1370),
     (1000,215,1215,35,1215)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h575 := GradeBelow.advance (b:=365) (m:=1) (o:=575) (j:=50) (e:=1654) (by decide) lo hi g over h568
    [(623,950,0,2323,0),(738,710,0,114,1710),(844,470,0,10,1470),(907,350,0,20,1350),
     (1000,215,1215,59,1215)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  have h580 := GradeBelow.advance (b:=365) (m:=1) (o:=580) (j:=50) (e:=1636) (by decide) lo hi g over h575
    [(613,970,0,2323,0),(730,730,0,114,1730),(834,490,0,27,1490),(907,350,0,5,1350),
     (1000,215,1215,77,1215)]
    (by decide) (by check_cost) (by as_aux_lemma => decide +kernel)
  obtain ⟨S,hS,short⟩ := GradeDense.short58 (by omega) hi g.start.root_mem g.start.legal over
  obtain ⟨hs,out⟩ := Finset.mem_filter.mp hS
  have := h580 S hs out
  omega

end JSP233.GradeBelow
