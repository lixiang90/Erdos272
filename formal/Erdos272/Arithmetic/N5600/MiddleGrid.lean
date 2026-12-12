module

public import Erdos272.Certificates.N5600.GridBands

@[expose] public section
namespace JSP233.GridWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows27 : List Row :=
  [mark 90 1 127,mark 100 1 553,mark 225 1 1550,mark 75 2 150,
   mark 80 2 223,mark 90 2 373,mark 65 3 17,mark 70 3 166,
   mark 75 3 86,mark 65 4 24,pin 30 4 73,pin 35 4 108,
   pin 40 4 97,pin 45 4 131,pin 50 4 143,pin 55 4 165,
   pin 60 3 152,pin 65 3 172]
theorem band27 : FiniteCuts19227.Band 27 27 5600 5999 :=
  bands (h:=4500) rows27 [17,19,21,22,23,24,25,30,35,40,45,50,55,60,65,70,75,80,90,100]
    989 1261 [5624,5652,5684,5722,5762,5808,5860,5920,5978,5999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows28 : List Row :=
  [mark 90 1 136,mark 100 1 553,mark 225 1 1550,mark 75 2 143,
   mark 80 2 223,mark 90 2 364,mark 65 3 112,mark 70 3 166,
   mark 75 3 93,mark 65 4 53,pin 30 5 62,pin 35 5 108,
   pin 40 4 97,pin 45 4 131,pin 50 4 143,pin 55 4 165,
   pin 60 4 152,pin 65 4 49]
theorem band28 : FiniteCuts19227.Band 28 28 5600 5999 :=
  bands (h:=4500) rows28 [17,20,22,23,24,25,26,30,35,40,45,50,55,60,65,70,75,80,90,100]
    1115 1134 [5612,5626,5642,5663,5688,5715,5749,5788,5829,5875,5922,5974,5999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows29 : List Row :=
  [mark 90 1 128,mark 100 1 553,mark 225 1 1550,mark 75 2 144,
   mark 80 2 223,mark 90 2 372,mark 65 3 97,mark 70 3 166,
   mark 75 3 92,mark 60 4 18,mark 65 4 116,mark 60 5 4,
   pin 30 5 43,pin 35 5 108,pin 40 5 97,pin 45 5 131,
   pin 50 4 143,pin 55 4 165,pin 60 4 132]
theorem band29 : FiniteCuts19227.Band 29 29 5600 5999 :=
  bands (h:=4500) rows29 [17,19,21,22,23,24,25,26,27,30,35,40,45,50,55,60,65,70,75,80,90,100]
    1208 1040 [5616,5636,5659,5684,5712,5746,5782,5824,5870,5919,5975,5999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.GridWindow
