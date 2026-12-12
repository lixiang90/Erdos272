module

public import Erdos272.Certificates.N6000.SlideBands

@[expose] public section
namespace JSP233.SlideWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows31 : List Row :=
  [mark 100 1 525,mark 225 1 1900,mark 75 2 58,mark 80 2 223,
   mark 90 2 500,mark 100 2 28,mark 65 3 41,mark 70 3 166,
   mark 75 3 179,mark 60 4 59,mark 65 4 173,mark 60 5 68,
   mark 60 6 18,pin 30 6 43,pin 35 6 108,pin 40 6 97,
   pin 45 5 131,pin 50 5 143,pin 55 5 165,pin 60 5 8]
theorem band31 : FiniteCuts19227.Band 31 31 6000 6499 :=
  bands (h:=4850) rows31 [18,19,21,22,23,24,25,26,27,30,35,40,45,50,55,60,65,70,75,80,90,100]
    1428 984 [6022,6048,6080,6119,6162,6213,6270,6335,6408,6481,6499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows32 : List Row :=
  [mark 100 1 525,mark 225 1 1900,mark 75 2 58,mark 80 2 223,
   mark 90 2 500,mark 100 2 28,mark 65 3 50,mark 70 3 166,
   mark 75 3 179,mark 60 4 60,mark 65 4 164,mark 55 5 11,
   mark 60 5 92,mark 55 6 9,pin 30 6 33,pin 35 6 108,
   pin 40 6 97,pin 45 6 131,pin 50 5 143,pin 55 5 147]
theorem band32 : FiniteCuts19227.Band 32 32 6000 6499 :=
  bands (h:=4850) rows32 [19,21,23,24,25,26,27,28,30,35,40,45,50,55,60,65,70,75,80,90,100]
    1441 947 [6028,6061,6100,6150,6209,6272,6346,6427,6499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows33 : List Row :=
  [mark 100 1 525,mark 225 1 1900,mark 75 2 58,mark 80 2 223,
   mark 90 2 500,mark 100 2 28,mark 65 3 60,mark 70 3 166,
   mark 75 3 179,mark 60 4 79,mark 65 4 154,mark 55 5 61,
   mark 60 5 73,mark 55 6 45,mark 55 7 5,pin 30 7 33,
   pin 35 7 108,pin 40 6 97,pin 45 6 131,pin 50 6 143,
   pin 55 5 56]
theorem band33 : FiniteCuts19227.Band 33 33 6000 6499 :=
  bands (h:=4850) rows33 [19,21,22,23,24,25,26,27,28,30,35,40,45,50,55,60,65,70,75,80,90,100]
    1584 837 [6040,6090,6150,6220,6296,6384,6480,6499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.SlideWindow
