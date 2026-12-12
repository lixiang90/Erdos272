module

public import Erdos272.Certificates.N6000.SlideBands

@[expose] public section
namespace JSP233.SlideWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows24 : List Row :=
  [mark 100 1 516,mark 225 1 1900,mark 80 2 150,mark 90 2 500,
   mark 100 2 37,mark 80 3 73,pin 30 4 122,pin 35 3 108,
   pin 40 3 97,pin 45 3 131,pin 50 3 143,pin 55 3 165,
   pin 60 3 152,pin 65 3 213,pin 70 2 95,pin 70 3 71,
   pin 75 2 236]
theorem band24 : FiniteCuts19227.Band 24 24 6000 6499 :=
  bands (h:=4850) rows24 [15,17,19,20,21,22,30,35,40,45,50,55,60,65,70,75,80,90,100]
    576 1849 [6093,6200,6324,6460,6499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows25 : List Row :=
  [mark 100 1 500,mark 225 1 1900,mark 80 2 126,mark 90 2 500,
   mark 100 2 53,mark 80 3 98,pin 30 4 97,pin 35 4 108,
   pin 40 3 97,pin 45 3 131,pin 50 3 143,pin 55 3 165,
   pin 60 3 152,pin 65 3 213,pin 70 2 127,pin 70 3 39,
   pin 75 2 236]
theorem band25 : FiniteCuts19227.Band 25 25 6000 6499 :=
  bands (h:=4850) rows25 [16,18,19,20,21,22,23,30,35,40,45,50,55,60,65,70,75,80,90,100]
    599 1825 [6072,6159,6260,6375,6498,6499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows26 : List Row :=
  [mark 100 1 521,mark 225 1 1900,mark 75 2 27,mark 80 2 223,
   mark 90 2 500,mark 100 2 32,mark 75 3 185,mark 75 4 20,
   pin 30 4 93,pin 35 4 108,pin 40 4 97,pin 45 4 131,
   pin 50 3 143,pin 55 3 165,pin 60 3 152,pin 65 3 213,
   pin 70 3 166,pin 75 2 6]
theorem band26 : FiniteCuts19227.Band 26 26 6000 6499 :=
  bands (h:=4850) rows26 [16,17,19,20,21,22,23,24,30,35,40,45,50,55,60,65,70,75,80,90,100]
    825 1598 [6042,6092,6150,6216,6296,6384,6473,6499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows27 : List Row :=
  [mark 100 1 505,mark 225 1 1900,mark 75 2 34,mark 80 2 223,
   mark 90 2 500,mark 100 2 48,mark 70 3 67,mark 75 3 203,
   mark 70 4 24,pin 30 4 73,pin 35 4 108,pin 40 4 97,
   pin 45 4 131,pin 50 4 143,pin 55 4 165,pin 60 3 152,
   pin 65 3 213,pin 70 3 76]
theorem band27 : FiniteCuts19227.Band 27 27 6000 6499 :=
  bands (h:=4850) rows27 [17,19,21,22,23,24,25,30,35,40,45,50,55,60,65,70,75,80,90,100]
    934 1489 [6027,6061,6104,6156,6214,6276,6348,6425,6499]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.SlideWindow
