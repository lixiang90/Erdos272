module

public import Erdos272.Certificates.N2600.FrontierBands

@[expose] public section
namespace JSP233.FrontierWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows26 : List Row :=
  [mark 60 1 111,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 223,mark 90 1 397,mark 45 2 76,mark 50 2 143,
   mark 55 2 165,mark 60 2 41,mark 40 3 161,mark 45 3 55,
   mark 40 4 124,mark 40 5 13,pin 225 5 406]
theorem band26 : FiniteCuts19227.Band 26 28 2600 2999 :=
  bands (h:=2700) rows26 [15,16,17,18,19,20,21,22,23,24,40,45,50,55,60,65,70,75,80,90]
    894 456 [2634,2676,2724,2776,2834,2896,2960,2999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows29 : List Row :=
  [mark 60 1 46,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 223,mark 90 1 448,mark 45 2 25,mark 50 2 143,
   mark 55 2 165,mark 60 2 107,mark 40 3 99,mark 45 3 107,
   mark 40 4 131,mark 40 5 6,mark 40 6 13,pin 225 5 356]
theorem band29 : FiniteCuts19227.Band 29 31 2600 2999 :=
  bands (h:=2700) rows29 [17,19,21,22,23,24,25,26,27,40,45,50,55,60,65,70,75,80,90]
    996 401 [2624,2653,2688,2730,2781,2840,2908,2986,2999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows32 : List Row :=
  [mark 65 1 209,mark 70 1 166,mark 75 1 236,mark 80 1 223,
   mark 90 1 500,mark 100 1 17,mark 50 2 96,mark 55 2 165,
   mark 60 2 152,mark 65 2 5,mark 40 3 37,mark 45 3 131,
   mark 50 3 48,mark 40 4 116,mark 40 5 32,mark 40 6 11,
   mark 40 7 12,pin 225 5 287]
theorem band32 : FiniteCuts19227.Band 32 34 2600 2999 :=
  bands (h:=2700) rows32 [19,21,22,23,24,25,26,27,28,29,40,45,50,55,60,65,70,75,80,90,100]
    1146 325 [2626,2660,2704,2760,2828,2912,2999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.FrontierWindow
