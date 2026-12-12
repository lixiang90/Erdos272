module

public import Erdos272.Certificates.N7500.WeightBands

@[expose] public section
namespace JSP233.WeightWindow
open WeightWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows45 : List Row :=
  [mark 225 1 3025,mark 90 2 188,mark 100 2 514,mark 225 2 307,
   mark 75 3 20,mark 80 3 211,mark 90 3 274,mark 70 4 126,
   mark 75 4 177,mark 65 5 145,mark 70 5 57,mark 60 6 119,
   mark 65 6 26,mark 55 7 32,mark 60 7 38,mark 55 8 63,
   mark 55 10 44,mark 55 11 6,pin 40 14 56,pin 40 15 7,
   pin 45 11 116,pin 50 10 129]
theorem band45 : FiniteCuts19227.Band 45 48 7500 7999 :=
  bands (h:=6050) rows45 [25,30,35,37,40,45,50,55,60,65,70,75,80,90,100]
    [7611,7752,7931,7999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows49 : List Row :=
  [mark 225 1 2999,mark 90 2 138,mark 100 2 514,mark 225 2 333,
   mark 80 3 181,mark 90 3 324,mark 70 4 76,mark 75 4 196,
   mark 80 4 31,mark 65 5 95,mark 70 5 107,mark 60 6 46,
   mark 65 6 76,mark 60 7 87,mark 55 8 54,mark 60 8 25,
   mark 55 9 68,mark 50 10 33,mark 55 10 23,mark 50 11 29,
   mark 50 14 18,pin 40 14 96,pin 45 14 71]
theorem band49 : FiniteCuts19227.Band 49 54 7500 7999 :=
  bands (h:=6050) rows49 [30,35,40,41,42,45,46,47,50,55,60,65,70,75,80,90,100]
    [7844,7999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows55 : List Row :=
  [mark 225 1 2996,mark 90 2 131,mark 100 2 514,mark 225 2 336,
   mark 80 3 147,mark 90 3 331,mark 70 4 15,mark 75 4 196,
   mark 80 4 65,mark 65 5 8,mark 70 5 168,mark 65 6 119,
   mark 60 7 14,mark 65 7 45,mark 60 8 85,mark 60 9 17,
   mark 55 10 14,mark 60 10 42,mark 55 11 46,pin 40 15 2,
   pin 45 15 66]
theorem band55 : FiniteCuts19227.Band 55 67 7500 7999 :=
  bands (h:=6050) rows55 [35,40,45,47,48,49,50,51,52,53,55,60,65,70,75,80,90,100]
    [7999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.WeightWindow
