module

public import Erdos272.Certificates.N5600.GridBands

@[expose] public section
namespace JSP233.GridWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows23 : List Row :=
  [mark 90 1 147,mark 100 1 553,mark 225 1 1550,mark 75 2 168,
   mark 80 2 223,mark 90 2 353,mark 70 3 166,mark 75 3 68,
   pin 30 4 142,pin 35 4 108,pin 40 4 97,pin 45 4 131,
   pin 50 4 143,pin 55 3 123,pin 55 4 42,pin 60 3 152,
   pin 65 3 213]
theorem band23 : FiniteCuts19227.Band 23 23 5600 5999 :=
  bands (h:=4500) rows23 [14,16,17,18,19,20,30,35,40,45,50,55,60,65,70,75,80,90,100]
    884 1366 [5624,5652,5685,5723,5766,5810,5856,5903,5951,5999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows24 : List Row :=
  [mark 90 1 138,mark 100 1 553,mark 225 1 1550,mark 75 2 154,
   mark 80 2 223,mark 90 2 362,mark 70 3 166,mark 75 3 82,
   pin 30 4 122,pin 35 4 108,pin 40 4 97,pin 45 4 131,
   pin 50 4 143,pin 55 3 119,pin 55 4 46,pin 60 3 152,
   pin 65 3 213]
theorem band24 : FiniteCuts19227.Band 24 24 5600 5999 :=
  bands (h:=4500) rows24 [15,17,19,20,21,22,30,35,40,45,50,55,60,65,70,75,80,90,100]
    904 1346 [5632,5670,5712,5760,5810,5863,5920,5980,5999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows25 : List Row :=
  [mark 90 1 122,mark 100 1 553,mark 225 1 1550,mark 75 2 140,
   mark 80 2 223,mark 90 2 378,mark 70 3 166,mark 75 3 96,
   pin 30 4 97,pin 35 4 108,pin 40 4 97,pin 45 4 131,
   pin 50 4 143,pin 55 3 43,pin 55 4 122,pin 60 3 152,
   pin 65 3 213]
theorem band25 : FiniteCuts19227.Band 25 25 5600 5999 :=
  bands (h:=4500) rows25 [16,18,19,20,21,22,23,30,35,40,45,50,55,60,65,70,75,80,90,100]
    921 1329 [5634,5676,5725,5777,5834,5896,5964,5999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows26 : List Row :=
  [mark 90 1 143,mark 100 1 553,mark 225 1 1550,mark 75 2 145,
   mark 80 2 223,mark 90 2 357,mark 70 3 147,mark 75 3 91,
   mark 70 4 20,pin 30 4 93,pin 35 4 108,pin 40 4 97,
   pin 45 4 131,pin 50 4 143,pin 55 3 148,pin 55 4 17,
   pin 60 3 152,pin 65 3 213]
theorem band26 : FiniteCuts19227.Band 26 26 5600 5999 :=
  bands (h:=4500) rows26 [16,17,19,20,21,22,23,24,30,35,40,45,50,55,60,65,70,75,80,90,100]
    934 1315 [5628,5661,5699,5740,5785,5834,5888,5951,5999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.GridWindow
