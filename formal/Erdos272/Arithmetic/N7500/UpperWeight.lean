module

public import Erdos272.Certificates.N7500.WeightBands

@[expose] public section
namespace JSP233.WeightWindow
open WeightWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows38 : List Row :=
  [mark 225 1 3025,mark 90 2 188,mark 100 2 514,mark 225 2 307,
   mark 75 3 20,mark 80 3 211,mark 90 3 274,mark 70 4 126,
   mark 75 4 177,mark 65 5 132,mark 70 5 57,mark 60 6 89,
   mark 65 6 39,mark 60 7 16,mark 60 8 43,mark 60 9 10,
   pin 35 9 59,pin 40 9 102,pin 45 8 116,pin 50 8 129,
   pin 55 7 143]
theorem band38 : FiniteCuts19227.Band 38 39 7500 7999 :=
  bands (h:=6050) rows38 [25,30,31,32,35,40,45,50,55,60,65,70,75,80,90,100]
    [7518,7537,7560,7592,7627,7668,7720,7781,7849,7925,7999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows40 : List Row :=
  [mark 225 1 3025,mark 90 2 188,mark 100 2 514,mark 225 2 307,
   mark 75 3 20,mark 80 3 211,mark 90 3 274,mark 70 4 126,
   mark 75 4 177,mark 65 5 145,mark 70 5 57,mark 60 6 101,
   mark 65 6 26,mark 55 7 19,mark 60 7 56,mark 55 8 37,
   mark 55 10 18,pin 35 10 37,pin 40 10 102,pin 45 10 116,
   pin 50 8 129,pin 55 8 71]
theorem band40 : FiniteCuts19227.Band 40 41 7500 7999 :=
  bands (h:=6050) rows40 [25,30,32,33,35,40,45,50,55,60,65,70,75,80,90,100]
    [7562,7640,7733,7844,7969,7999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows42 : List Row :=
  [mark 225 1 3025,mark 90 2 188,mark 100 2 514,mark 225 2 307,
   mark 75 3 20,mark 80 3 211,mark 90 3 274,mark 70 4 126,
   mark 75 4 177,mark 65 5 145,mark 70 5 57,mark 60 6 119,
   mark 65 6 26,mark 55 7 1,mark 60 7 38,mark 55 8 85,
   mark 55 9 44,mark 55 12 15,pin 35 12 19,pin 40 12 102,
   pin 45 9 68,pin 45 12 48,pin 50 9 129]
theorem band42 : FiniteCuts19227.Band 42 44 7500 7999 :=
  bands (h:=6050) rows42 [25,30,34,35,40,45,50,55,60,65,70,75,80,90,100]
    [7545,7600,7668,7752,7849,7960,7999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.WeightWindow
