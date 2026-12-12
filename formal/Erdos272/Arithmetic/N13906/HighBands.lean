module

public import Erdos272.Certificates.N15853.DenseBands

@[expose] public section
namespace JSP233.FringeWindow
open AnchorWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows53 : List AnchorWindow.Row :=
  [mark 1 5550,mark 2 1851,mark 3 925,mark 4 555,
   mark 5 371,mark 6 265,mark 7 199,mark 8 147,
   mark 9 118,mark 10 79,mark 11 66,mark 13 38,
   pin 25 30 128,pin 28 25 17,pin 31 25 12,pin 40 22 17,
   pin 43 15 32,pin 43 18 33,pin 46 15 69,pin 49 12 75,
   pin 52 12 78,pin 55 10 84,pin 58 10 89,pin 61 8 71,
   pin 61 10 23]
theorem band53 : FiniteCuts19227.Band 53 54 13906 15852 :=
  DenseWindow.bands (h:=11100) rows53 [25,28,31,34,37,40,43,46,49,52,55,58,61]
    [13930,13963,14012,14072,14148,14244,14363,14508,14688,14896,15134,15392,15662,15852]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows55 : List AnchorWindow.Row :=
  [mark 1 5550,mark 2 1850,mark 3 926,mark 4 555,
   mark 5 370,mark 6 265,mark 7 199,mark 8 144,
   mark 9 116,mark 10 87,mark 11 49,mark 12 43,
   mark 13 8,pin 25 30 125,pin 28 30 17,pin 31 30 16,
   pin 34 30 10,pin 43 15 41,pin 46 15 69,pin 49 12 75,
   pin 52 12 78,pin 55 12 84,pin 58 10 89,pin 61 8 93]
theorem band55 : FiniteCuts19227.Band 55 56 13906 15852 :=
  DenseWindow.bands (h:=11100) rows55 [25,28,31,34,37,40,43,46,49,52,55,58,61]
    [13960,14034,14130,14256,14410,14600,14835,15106,15412,15740,15852]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows57 : List AnchorWindow.Row :=
  [mark 1 5501,mark 2 1834,mark 3 917,mark 4 550,
   mark 5 367,mark 6 262,mark 7 197,mark 8 153,
   mark 9 123,mark 10 89,mark 11 74,mark 12 29,
   mark 14 22,pin 25 30 137,pin 28 30 18,pin 31 30 17,
   pin 34 30 14,pin 37 25 5,pin 46 15 69,pin 49 15 75,
   pin 52 12 78,pin 55 12 84,pin 58 10 89,pin 61 10 37]
theorem band57 : FiniteCuts19227.Band 57 58 13906 15852 :=
  DenseWindow.bands (h:=11000) rows57 [25,28,31,34,37,40,43,46,49,52,55,58,61]
    [13967,14045,14147,14279,14440,14637,14872,15139,15435,15740,15852]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.FringeWindow
