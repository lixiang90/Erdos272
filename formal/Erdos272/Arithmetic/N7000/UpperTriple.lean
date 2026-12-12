module

public import Erdos272.Certificates.N7000.TripleBands

@[expose] public section
namespace JSP233.TripleWindow
open TripleWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows37 : List Row :=
  [mark 225 1 2825,mark 90 2 321,mark 100 2 514,mark 225 2 107,
   mark 75 3 120,mark 80 3 211,mark 90 3 141,mark 65 4 23,
   mark 70 4 183,mark 75 4 77,mark 60 5 25,mark 65 5 147,
   mark 60 6 118,mark 60 7 8,mark 60 8 1,pin 35 8 72,
   pin 40 8 102,pin 45 8 116,pin 50 7 129,pin 55 7 143,
   pin 60 6 7]
theorem band37 : FiniteCuts19227.Band 37 37 7000 7499 :=
  bands (h:=5650) rows37 [25,29,30,31,35,40,45,50,55,60,65,70,75,80,90,100]
    [7052,7119,7200,7301,7416,7499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows38 : List Row :=
  [mark 225 1 2825,mark 90 2 321,mark 100 2 514,mark 225 2 107,
   mark 75 3 120,mark 80 3 211,mark 90 3 141,mark 65 4 23,
   mark 70 4 183,mark 75 4 77,mark 60 5 25,mark 65 5 147,
   mark 60 6 118,mark 55 8 16,mark 60 8 15,mark 55 9 10,
   pin 35 9 55,pin 40 8 102,pin 45 8 116,pin 50 7 89,
   pin 50 8 41,pin 55 7 119]
theorem band38 : FiniteCuts19227.Band 38 38 7000 7499 :=
  bands (h:=5650) rows38 [25,30,31,32,35,40,45,50,55,60,65,70,75,80,90,100]
    [7064,7140,7236,7347,7479,7499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows39 : List Row :=
  [mark 225 1 2825,mark 90 2 321,mark 100 2 514,mark 225 2 107,
   mark 75 3 120,mark 80 3 211,mark 90 3 141,mark 65 4 23,
   mark 70 4 183,mark 75 4 77,mark 60 5 42,mark 65 5 147,
   mark 55 6 3,mark 60 6 115,mark 55 7 82,mark 55 9 22,
   mark 55 10 18,pin 35 9 55,pin 40 9 102,pin 45 9 116,
   pin 50 8 14,pin 50 9 116,pin 55 7 21]
theorem band39 : FiniteCuts19227.Band 39 40 7000 7499 :=
  bands (h:=5650) rows39 [25,30,31,32,35,40,45,50,55,60,65,70,75,80,90,100]
    [7029,7067,7110,7164,7227,7301,7390,7489,7499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows41 : List Row :=
  [mark 225 1 2825,mark 90 2 321,mark 100 2 514,mark 225 2 107,
   mark 75 3 120,mark 80 3 211,mark 90 3 141,mark 65 4 23,
   mark 70 4 183,mark 75 4 77,mark 60 5 42,mark 65 5 147,
   mark 55 6 15,mark 60 6 115,mark 55 7 49,mark 55 8 65,
   mark 55 11 16,pin 35 11 32,pin 40 11 102,pin 45 9 101,
   pin 45 11 16,pin 50 8 129]
theorem band41 : FiniteCuts19227.Band 41 42 7000 7499 :=
  bands (h:=5650) rows41 [25,30,33,34,35,40,45,50,55,60,65,70,75,80,90,100]
    [7075,7169,7290,7432,7499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.TripleWindow
