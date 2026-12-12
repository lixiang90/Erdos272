module

public import Erdos272.Certificates.N7000.TripleBands

@[expose] public section
namespace JSP233.TripleWindow
open TripleWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows25 : List Row :=
  [mark 225 1 2825,mark 90 2 309,mark 100 2 514,mark 225 2 107,
   mark 80 3 211,mark 90 3 153,pin 30 4 96,pin 30 6 18,
   pin 35 4 89,pin 40 4 102,pin 45 4 116,pin 50 4 129,
   pin 55 4 143,pin 60 4 156,pin 65 3 7,pin 65 4 163,
   pin 70 3 183,pin 75 3 196]
theorem band25 : FiniteCuts19227.Band 25 25 7000 7499 :=
  bands (h:=5650) rows25 [17,18,19,20,21,22,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [7060,7130,7208,7293,7388,7488,7499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows26 : List Row :=
  [mark 225 1 2825,mark 90 2 308,mark 100 2 514,mark 225 2 107,
   mark 80 3 211,mark 90 3 154,mark 80 4 1,pin 30 4 80,
   pin 30 7 22,pin 35 4 89,pin 40 4 102,pin 45 4 116,
   pin 50 4 129,pin 55 4 143,pin 60 4 156,pin 65 4 170,
   pin 70 3 183,pin 75 3 196]
theorem band26 : FiniteCuts19227.Band 26 26 7000 7499 :=
  bands (h:=5650) rows26 [18,19,21,22,23,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [7052,7113,7183,7263,7355,7455,7499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows27 : List Row :=
  [mark 225 1 2825,mark 90 2 308,mark 100 2 514,mark 225 2 107,
   mark 80 3 171,mark 90 3 154,mark 80 4 41,pin 30 6 70,
   pin 30 8 18,pin 35 4 89,pin 40 4 102,pin 45 4 116,
   pin 50 4 129,pin 55 4 143,pin 60 4 156,pin 65 3 157,
   pin 65 4 13,pin 70 3 183,pin 75 3 196]
theorem band27 : FiniteCuts19227.Band 27 27 7000 7499 :=
  bands (h:=5650) rows27 [19,21,22,23,24,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [7047,7104,7172,7248,7336,7432,7499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows28 : List Row :=
  [mark 225 1 2825,mark 90 2 308,mark 100 2 514,mark 225 2 107,
   mark 75 3 28,mark 80 3 211,mark 90 3 154,mark 75 4 87,
   pin 30 6 4,pin 30 8 72,pin 35 5 89,pin 40 5 102,
   pin 45 4 116,pin 50 4 129,pin 55 4 143,pin 60 4 156,
   pin 65 4 170,pin 70 3 183,pin 75 3 82]
theorem band28 : FiniteCuts19227.Band 28 28 7000 7499 :=
  bands (h:=5650) rows28 [20,22,23,24,25,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [7026,7056,7092,7138,7191,7248,7315,7392,7472,7499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.TripleWindow
