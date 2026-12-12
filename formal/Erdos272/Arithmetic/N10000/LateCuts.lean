module

public import Erdos272.Certificates.N10000.SpacingBands

@[expose] public section
namespace JSP233.SpacingWindow
open AnchorWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows42 : List AnchorWindow.Row :=
  [mark 1 4000,mark 2 1334,mark 3 667,mark 4 400,
   mark 5 267,mark 6 102,mark 7 143,mark 8 44,
   pin 40 10 75,pin 40 12 27,pin 45 8 116,pin 50 8 129,
   pin 55 8 143,pin 60 8 156,pin 65 8 63]
theorem band42 : FiniteCuts19227.Band 42 44 10000 10999 :=
  bands (h:=8000) rows42 [25,30,35,40,45,50,55,60,65]
    [10100,10220,10360,10520,10704,10902,10999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows45 : List AnchorWindow.Row :=
  [mark 1 3900,mark 2 1300,mark 3 650,mark 4 391,
   mark 5 260,mark 6 186,mark 7 140,mark 8 31,
   mark 10 12,pin 40 10 103,pin 45 10 116,pin 50 8 129,
   pin 55 8 143,pin 60 8 107]
theorem band45 : FiniteCuts19227.Band 45 48 10000 10999 :=
  bands (h:=7800) rows45 [25,30,35,40,45,50,55,60]
    [10088,10192,10309,10444,10585,10736,10883,10999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows49 : List AnchorWindow.Row :=
  [mark 1 3901,mark 2 1300,mark 3 650,mark 4 391,
   mark 5 260,mark 6 186,mark 7 140,mark 8 4,
   mark 9 85,mark 10 34,pin 45 12 116,pin 50 10 129,
   pin 55 10 143,pin 60 8 27]
theorem band49 : FiniteCuts19227.Band 49 54 10000 10999 :=
  bands (h:=7800) rows49 [30,35,40,45,50,55,60]
    [10136,10296,10480,10683,10893,10999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows55 : List AnchorWindow.Row :=
  [mark 1 3900,mark 2 1301,mark 3 650,mark 4 312,
   mark 5 260,mark 6 186,mark 7 140,mark 8 79,
   mark 10 71,mark 11 60,mark 15 18,pin 50 15 51,
   pin 55 12 141,pin 55 15 3]
theorem band55 : FiniteCuts19227.Band 55 67 10000 10999 :=
  bands (h:=7800) rows55 [35,40,45,50,55]
    [10341,10744,10999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.SpacingWindow
