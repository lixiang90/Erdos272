module

public import Erdos272.Certificates.N10000.SpacingBands

@[expose] public section
namespace JSP233.SpacingWindow
open AnchorWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows30 : List AnchorWindow.Row :=
  [mark 1 4000,mark 2 1334,mark 3 359,mark 4 93,
   pin 30 5 75,pin 35 5 89,pin 40 5 102,pin 45 5 116,
   pin 50 5 129,pin 55 5 143,pin 60 5 156,pin 65 3 170,
   pin 70 3 183,pin 75 3 196,pin 80 3 211,pin 85 3 223,
   pin 90 3 238,pin 95 3 11]
theorem band30 : FiniteCuts19227.Band 30 32 10000 10999 :=
  bands (h:=8000) rows30 [25,30,35,40,45,50,55,60,65,70,75,80,85,90,95]
    [10080,10173,10279,10396,10528,10668,10815,10965,10999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows33 : List AnchorWindow.Row :=
  [mark 1 4000,mark 2 1334,mark 3 662,mark 4 397,
   mark 5 76,pin 30 8 75,pin 35 8 89,pin 40 5 59,
   pin 40 8 43,pin 45 5 116,pin 50 5 129,pin 55 5 143,
   pin 60 5 156,pin 65 5 170,pin 70 5 183,pin 75 3 20,
   pin 75 5 176]
theorem band33 : FiniteCuts19227.Band 33 35 10000 10999 :=
  bands (h:=8000) rows33 [25,30,35,40,45,50,55,60,65,70,75]
    [10048,10106,10170,10248,10334,10431,10535,10643,10757,10872,10982,10999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows36 : List AnchorWindow.Row :=
  [mark 1 4000,mark 2 1334,mark 3 667,mark 4 400,
   mark 5 15,mark 6 65,mark 7 22,pin 35 8 89,
   pin 40 8 102,pin 45 5 116,pin 50 5 129,pin 55 5 143,
   pin 60 5 157,pin 65 5 170,pin 70 5 183,pin 75 5 163]
theorem band36 : FiniteCuts19227.Band 36 38 10000 10999 :=
  bands (h:=8000) rows36 [25,30,35,40,45,50,55,60,65,70,75]
    [10038,10084,10137,10200,10272,10360,10456,10560,10675,10798,10921,10999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows39 : List AnchorWindow.Row :=
  [mark 1 4000,mark 2 1334,mark 3 667,mark 4 400,
   mark 5 207,mark 6 148,mark 7 58,pin 35 8 89,
   pin 40 8 103,pin 45 8 116,pin 50 8 129,pin 55 8 144,
   pin 60 5 156,pin 65 5 170,pin 70 5 37]
theorem band39 : FiniteCuts19227.Band 39 41 10000 10999 :=
  bands (h:=8000) rows39 [25,30,35,40,45,50,55,60,65,70]
    [10050,10112,10184,10272,10369,10480,10603,10736,10877,10999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.SpacingWindow
