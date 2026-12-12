module

public import Erdos272.Certificates.N6500.RowBands

@[expose] public section
namespace JSP233.RowWindow
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows24 : List Row :=
  [mark 100 1 316,mark 225 1 2300,mark 80 2 114,mark 90 2 500,
   mark 100 2 237,mark 80 3 109,pin 30 4 122,pin 35 4 108,
   pin 40 3 97,pin 45 3 131,pin 50 3 143,pin 55 3 165,
   pin 60 3 152,pin 65 3 213,pin 70 3 166,pin 75 2 39,
   pin 75 3 197]
theorem band24 : FiniteCuts19227.Band 24 24 6500 6999 :=
  bands (h:=5250) rows24 [15,17,19,20,21,22,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [6590,6696,6818,6950,6999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows25 : List Row :=
  [mark 100 1 300,mark 225 1 2300,mark 80 2 93,mark 90 2 500,
   mark 100 2 253,mark 80 3 130,pin 30 4 97,pin 35 4 108,
   pin 40 4 97,pin 45 3 131,pin 50 3 143,pin 55 3 165,
   pin 60 3 152,pin 65 3 213,pin 70 3 166,pin 75 2 60,
   pin 75 3 176]
theorem band25 : FiniteCuts19227.Band 25 25 6500 6999 :=
  bands (h:=5250) rows25 [16,18,19,20,21,22,23,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [6577,6668,6776,6895,6999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows26 : List Row :=
  [mark 100 1 321,mark 225 1 2300,mark 80 2 45,mark 90 2 500,
   mark 100 2 232,mark 80 3 178,pin 30 4 93,pin 35 4 108,
   pin 40 4 97,pin 45 4 131,pin 50 3 143,pin 55 3 165,
   pin 60 3 152,pin 65 3 213,pin 70 3 166,pin 75 2 219,
   pin 75 3 17]
theorem band26 : FiniteCuts19227.Band 26 26 6500 6999 :=
  bands (h:=5250) rows26 [17,20,21,22,23,24,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [6552,6617,6693,6784,6886,6993,6999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows27 : List Row :=
  [mark 100 1 305,mark 225 1 2300,mark 80 2 123,mark 90 2 500,
   mark 100 2 248,mark 75 3 169,mark 80 3 100,mark 75 4 24,
   pin 30 4 73,pin 35 4 108,pin 40 4 97,pin 45 4 131,
   pin 50 4 143,pin 55 4 165,pin 60 3 152,pin 65 3 213,
   pin 70 3 166,pin 75 3 43]
theorem band27 : FiniteCuts19227.Band 27 27 6500 6999 :=
  bands (h:=5250) rows27 [17,19,21,22,23,24,25,30,35,40,45,50,55,60,65,70,75,80,90,100]
    [6536,6578,6630,6691,6762,6840,6929,6999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.RowWindow
