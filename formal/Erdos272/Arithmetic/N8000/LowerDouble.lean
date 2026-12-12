module

public import Erdos272.Certificates.N8000.DoubleBands

@[expose] public section
namespace JSP233.DoubleWindow
open DoubleWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows27 : List Row :=
  [mark 225 1 3250,mark 100 2 394,mark 225 2 532,mark 90 3 198,
   mark 100 3 121,mark 90 4 41,pin 30 6 70,pin 30 8 18,
   pin 35 4 89,pin 40 4 102,pin 45 4 116,pin 50 4 129,
   pin 55 4 143,pin 60 3 5,pin 60 4 151,pin 65 3 170,
   pin 70 3 183,pin 75 3 196,pin 80 2 211,pin 85 2 223]
theorem band27 : FiniteCuts19227.Band 27 28 8000 8499 :=
  bands (h:=6500) rows27 [19,21,22,23,24,30,35,40,45,50,55,60,65,70,75,80,85,90,100]
    [8026,8060,8100,8145,8204,8275,8352,8436,8499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows29 : List Row :=
  [mark 225 1 3250,mark 90 2 38,mark 100 2 514,mark 225 2 532,
   mark 90 3 424,mark 80 4 120,pin 30 8 75,pin 35 5 81,
   pin 35 6 8,pin 40 5 102,pin 45 5 116,pin 50 4 129,
   pin 55 4 143,pin 60 4 156,pin 65 4 170,pin 70 3 133,
   pin 70 4 51,pin 75 3 196,pin 80 3 92]
theorem band29 : FiniteCuts19227.Band 29 29 8000 8499 :=
  bands (h:=6500) rows29 [21,23,24,25,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [8086,8190,8316,8460,8499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows30 : List Row :=
  [mark 225 1 3250,mark 90 2 38,mark 100 2 514,mark 225 2 532,
   mark 80 3 66,mark 90 3 424,mark 75 4 42,mark 80 4 146,
   pin 30 8 61,pin 35 5 8,pin 35 6 81,pin 40 5 102,
   pin 45 5 116,pin 50 5 129,pin 55 5 143,pin 60 4 156,
   pin 65 4 170,pin 70 4 183,pin 75 3 155]
theorem band30 : FiniteCuts19227.Band 30 30 8000 8499 :=
  bands (h:=6500) rows30 [22,24,25,26,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [8072,8160,8265,8388,8499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows31 : List Row :=
  [mark 225 1 3250,mark 90 2 38,mark 100 2 514,mark 225 2 532,
   mark 80 3 104,mark 90 3 424,mark 75 4 135,mark 80 4 107,
   mark 70 5 5,mark 75 5 62,pin 30 8 47,pin 35 8 89,
   pin 40 7 100,pin 40 8 2,pin 45 5 116,pin 50 5 129,
   pin 55 5 143,pin 60 5 156,pin 65 4 170,pin 70 4 178]
theorem band31 : FiniteCuts19227.Band 31 31 8000 8499 :=
  bands (h:=6500) rows31 [23,24,25,26,27,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [8066,8149,8250,8368,8499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.DoubleWindow
