module

public import Erdos272.Certificates.N8000.DoubleBands

@[expose] public section
namespace JSP233.DoubleWindow
open DoubleWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows42 : List Row :=
  [mark 225 1 3250,mark 90 2 38,mark 100 2 514,mark 225 2 532,
   mark 80 3 118,mark 90 3 424,mark 70 4 36,mark 75 4 196,
   mark 80 4 93,mark 65 5 70,mark 70 5 147,mark 60 6 55,
   mark 65 6 101,mark 60 7 81,mark 55 8 70,mark 60 8 22,
   mark 55 9 60,mark 55 12 15,pin 35 12 54,pin 40 12 102,
   pin 45 10 52,pin 45 11 65,pin 50 9 129]
theorem band42 : FiniteCuts19227.Band 42 44 8000 8499 :=
  bands (h:=6500) rows42 [25,30,34,35,40,45,50,55,60,65,70,75,80,90,100]
    [8040,8092,8154,8232,8324,8436,8499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows45 : List Row :=
  [mark 225 1 3250,mark 90 2 38,mark 100 2 514,mark 225 2 532,
   mark 80 3 118,mark 90 3 424,mark 70 4 36,mark 75 4 196,
   mark 80 4 93,mark 65 5 70,mark 70 5 147,mark 60 6 55,
   mark 65 6 101,mark 60 7 87,mark 55 8 76,mark 60 8 16,
   mark 55 10 48,mark 55 11 21,pin 35 15 17,pin 40 15 73,
   pin 45 11 116,pin 50 10 129]
theorem band45 : FiniteCuts19227.Band 45 48 8000 8499 :=
  bands (h:=6500) rows45 [25,30,35,37,40,45,50,55,60,65,70,75,80,90,100]
    [8086,8200,8346,8499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows49 : List Row :=
  [mark 225 1 3224,mark 100 2 502,mark 225 2 558,mark 80 3 68,
   mark 90 3 461,mark 100 3 13,mark 75 4 182,mark 80 4 143,
   mark 65 5 20,mark 70 5 183,mark 75 5 14,mark 60 6 5,
   mark 65 6 151,mark 60 7 95,mark 55 8 33,mark 60 8 58,
   mark 55 9 73,mark 50 10 22,mark 55 10 38,mark 50 11 37,
   mark 50 14 18,pin 40 14 102,pin 45 14 94,pin 50 11 4]
theorem band49 : FiniteCuts19227.Band 49 54 8000 8499 :=
  bands (h:=6500) rows49 [30,35,40,41,45,46,47,50,55,60,65,70,75,80,90,100]
    [8288,8499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows55 : List Row :=
  [mark 225 1 3221,mark 100 2 495,mark 225 2 561,mark 80 3 34,
   mark 90 3 461,mark 100 3 20,mark 75 4 121,mark 80 4 177,
   mark 70 5 116,mark 75 5 75,mark 65 6 62,mark 70 6 68,
   mark 65 7 67,mark 60 8 48,mark 65 8 43,mark 60 9 53,
   mark 55 10 4,mark 60 10 56,mark 55 11 50,mark 55 12 7,
   pin 45 15 97]
theorem band55 : FiniteCuts19227.Band 55 67 8000 8499 :=
  bands (h:=6500) rows55 [35,40,45,47,48,49,50,51,52,53,55,60,65,70,75,80,90,100]
    [8499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.DoubleWindow
