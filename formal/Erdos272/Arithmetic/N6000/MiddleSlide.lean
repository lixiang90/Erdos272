module

public import Erdos272.Certificates.N6000.SlideBands

@[expose] public section
namespace JSP233.SlideWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows28 : List Row :=
  [mark 100 1 525,mark 225 1 1900,mark 75 2 38,mark 80 2 223,
   mark 90 2 500,mark 100 2 28,mark 65 3 3,mark 70 3 166,
   mark 75 3 199,mark 65 4 80,pin 30 5 73,pin 35 5 108,
   pin 40 5 97,pin 45 4 131,pin 50 4 143,pin 55 4 165,
   pin 60 4 152,pin 65 3 131]
theorem band28 : FiniteCuts19227.Band 28 28 6000 6499 :=
  bands (h:=4850) rows28 [17,20,22,23,24,25,30,35,40,45,50,55,60,65,70,75,80,90,100]
    1100 1323 [6016,6036,6060,6088,6120,6160,6204,6255,6312,6375,6440,6499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows29 : List Row :=
  [mark 100 1 525,mark 225 1 1900,mark 75 2 47,mark 80 2 223,
   mark 90 2 500,mark 100 2 28,mark 65 3 29,mark 70 3 166,
   mark 75 3 190,mark 65 4 138,mark 65 5 4,pin 30 5 62,
   pin 35 5 108,pin 40 5 97,pin 45 5 131,pin 50 4 143,
   pin 55 4 165,pin 60 4 152,pin 65 4 44]
theorem band29 : FiniteCuts19227.Band 29 29 6000 6499 :=
  bands (h:=4850) rows29 [17,19,21,22,23,24,25,26,30,35,40,45,50,55,60,65,70,75,80,90,100]
    1204 1218 [6016,6036,6060,6087,6120,6157,6200,6252,6307,6370,6438,6499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows30 : List Row :=
  [mark 100 1 525,mark 225 1 1900,mark 75 2 58,mark 80 2 223,
   mark 90 2 500,mark 100 2 28,mark 65 3 49,mark 70 3 166,
   mark 75 3 179,mark 60 4 51,mark 65 4 165,mark 60 5 64,
   pin 30 6 53,pin 30 7 9,pin 35 6 108,pin 40 5 97,
   pin 45 5 131,pin 50 5 143,pin 55 5 165,pin 60 4 39]
theorem band30 : FiniteCuts19227.Band 30 30 6000 6499 :=
  bands (h:=4850) rows30 [18,19,21,22,23,24,25,26,30,35,40,45,50,55,60,65,70,75,80,90,100]
    1359 1043 [6012,6026,6047,6072,6100,6132,6170,6214,6264,6318,6376,6436,6499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.SlideWindow
