module

public import Erdos272.Certificates.N7000.TripleBands

@[expose] public section
namespace JSP233.TripleWindow
open TripleWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows33 : List Row :=
  [mark 225 1 2825,mark 90 2 321,mark 100 2 514,mark 225 2 107,
   mark 75 3 120,mark 80 3 211,mark 90 3 141,mark 65 4 8,
   mark 70 4 183,mark 75 4 77,mark 65 5 149,mark 65 6 14,
   pin 30 8 32,pin 35 8 89,pin 40 6 65,pin 40 8 37,
   pin 45 6 116,pin 50 6 129,pin 55 6 143,pin 60 5 156]
theorem band33 : FiniteCuts19227.Band 33 33 7000 7499 :=
  bands (h:=5650) rows33 [20,25,26,27,28,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [7015,7036,7059,7090,7128,7172,7223,7283,7348,7420,7499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows34 : List Row :=
  [mark 225 1 2825,mark 90 2 321,mark 100 2 514,mark 225 2 107,
   mark 75 3 120,mark 80 3 211,mark 90 3 141,mark 65 4 7,
   mark 70 4 183,mark 75 4 77,mark 65 5 155,mark 60 6 44,
   mark 65 6 9,pin 30 9 16,pin 35 9 89,pin 40 7 2,
   pin 40 8 100,pin 45 6 116,pin 50 6 129,pin 55 6 143,
   pin 60 5 113]
theorem band34 : FiniteCuts19227.Band 34 34 7000 7499 :=
  bands (h:=5650) rows34 [20,25,26,27,28,29,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [7020,7049,7080,7120,7168,7224,7290,7368,7452,7499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows35 : List Row :=
  [mark 225 1 2825,mark 90 2 321,mark 100 2 514,mark 225 2 107,
   mark 75 3 120,mark 80 3 211,mark 90 3 141,mark 65 4 23,
   mark 70 4 183,mark 75 4 77,mark 60 5 26,mark 65 5 147,
   mark 60 6 95,mark 60 7 3,pin 30 10 16,pin 35 10 89,
   pin 40 7 102,pin 45 7 116,pin 50 7 129,pin 55 6 143,
   pin 60 6 34]
theorem band35 : FiniteCuts19227.Band 35 35 7000 7499 :=
  bands (h:=5650) rows35 [20,25,27,28,29,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [7031,7072,7122,7185,7259,7344,7440,7499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows36 : List Row :=
  [mark 225 1 2825,mark 90 2 321,mark 100 2 514,mark 225 2 107,
   mark 75 3 120,mark 80 3 211,mark 90 3 141,mark 65 4 23,
   mark 70 4 183,mark 75 4 77,mark 60 5 26,mark 65 5 147,
   mark 60 6 118,mark 60 7 9,pin 35 8 8,pin 35 10 82,
   pin 40 8 102,pin 45 7 116,pin 50 7 129,pin 55 7 143,
   pin 60 6 4]
theorem band36 : FiniteCuts19227.Band 36 36 7000 7499 :=
  bands (h:=5650) rows36 [20,25,28,29,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [7040,7095,7161,7236,7320,7425,7499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.TripleWindow
