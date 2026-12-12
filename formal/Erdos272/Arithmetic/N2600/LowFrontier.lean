module

public import Erdos272.Certificates.N2600.FrontierBands

@[expose] public section
namespace JSP233.FrontierWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows16 : List Row :=
  [mark 40 1 408,mark 45 1 131,mark 50 1 143,mark 55 1 165,
   mark 60 1 152,mark 65 1 213,mark 70 1 133,pin 225 2 1295]
theorem band16 : FiniteCuts19227.Band 16 19 2600 2999 :=
  bands (h:=2700) rows16 [11,13,14,40,45,50,55,60,65,70]
    73 1277 [2666,2740,2818,2898,2978,2999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows20 : List Row :=
  [mark 45 1 57,mark 50 1 143,mark 55 1 165,mark 60 1 152,
   mark 65 1 213,mark 70 1 166,mark 75 1 236,mark 80 1 216,
   mark 40 2 358,mark 45 2 75,mark 40 3 15,pin 225 3 811]
theorem band20 : FiniteCuts19227.Band 20 22 2600 2999 :=
  bands (h:=2700) rows20 [13,15,16,17,40,45,50,55,60,65,70,75,80]
    510 838 [2660,2725,2793,2863,2936,2999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows23 : List Row :=
  [mark 55 1 109,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 223,mark 90 1 241,mark 40 2 114,
   mark 45 2 131,mark 50 2 143,mark 55 2 57,mark 40 3 206,
   mark 40 4 17,pin 225 4 563]
theorem band23 : FiniteCuts19227.Band 23 25 2600 2999 :=
  bands (h:=2700) rows23 [13,14,15,16,17,18,19,20,21,40,45,50,55,60,65,70,75,80,90]
    740 608 [2640,2688,2740,2796,2854,2912,2973,2999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.FrontierWindow
