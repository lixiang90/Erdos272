module

public import Erdos272.Certificates.N7500.WeightBands

@[expose] public section
namespace JSP233.WeightWindow
open WeightWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows30 : List Row :=
  [mark 225 1 3025,mark 90 2 174,mark 100 2 514,mark 225 2 307,
   mark 80 3 203,mark 90 3 288,mark 75 4 182,mark 80 4 9,
   mark 70 5 12,mark 75 5 15,pin 30 8 15,pin 30 10 32,
   pin 35 5 89,pin 40 5 102,pin 45 5 116,pin 50 5 129,
   pin 55 5 143,pin 60 4 156,pin 65 4 170,pin 70 4 172]
theorem band30 : FiniteCuts19227.Band 30 30 7500 7999 :=
  bands (h:=6050) rows30 [20,22,23,24,25,26,27,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [7535,7584,7640,7700,7768,7849,7936,7999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows31 : List Row :=
  [mark 225 1 3025,mark 90 2 188,mark 100 2 514,mark 225 2 307,
   mark 75 3 6,mark 80 3 211,mark 90 3 274,mark 70 4 51,
   mark 75 4 191,mark 70 5 67,pin 30 6 8,pin 30 8 39,
   pin 35 6 89,pin 40 6 102,pin 45 5 116,pin 50 5 129,
   pin 55 5 143,pin 60 5 156,pin 65 4 170,pin 70 4 66]
theorem band31 : FiniteCuts19227.Band 31 31 7500 7999 :=
  bands (h:=6050) rows31 [20,23,24,25,26,27,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [7540,7587,7644,7713,7794,7880,7976,7999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows32 : List Row :=
  [mark 225 1 3025,mark 90 2 188,mark 100 2 514,mark 225 2 307,
   mark 75 3 5,mark 80 3 211,mark 90 3 274,mark 70 4 97,
   mark 75 4 192,mark 65 5 3,mark 70 5 86,pin 30 8 32,
   pin 35 6 46,pin 35 8 43,pin 40 6 102,pin 45 6 116,
   pin 50 5 129,pin 55 5 143,pin 60 5 156,pin 65 5 168]
theorem band32 : FiniteCuts19227.Band 32 32 7500 7999 :=
  bands (h:=6050) rows32 [20,24,25,26,27,28,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [7533,7572,7624,7685,7753,7830,7917,7999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows33 : List Row :=
  [mark 225 1 3025,mark 90 2 188,mark 100 2 514,mark 225 2 307,
   mark 75 3 20,mark 80 3 211,mark 90 3 274,mark 70 4 111,
   mark 75 4 177,mark 65 5 74,mark 70 5 72,mark 65 6 2,
   pin 30 8 32,pin 35 8 89,pin 40 6 102,pin 45 6 116,
   pin 50 6 129,pin 55 6 143,pin 60 5 156,pin 65 5 95]
theorem band33 : FiniteCuts19227.Band 33 33 7500 7999 :=
  bands (h:=6050) rows33 [20,25,26,27,28,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [7533,7573,7624,7684,7750,7830,7920,7999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.WeightWindow
