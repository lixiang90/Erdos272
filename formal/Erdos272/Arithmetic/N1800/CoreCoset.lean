module

public import Erdos272.Certificates.N1800.CosetBands

@[expose] public section
namespace JSP233.CosetWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows25 : List Row :=
  [mark 48 1 3,mark 50 1 61,mark 52 1 54,mark 54 1 69,
   mark 56 1 62,mark 58 1 62,mark 60 1 70,mark 62 1 89,
   mark 64 1 65,mark 66 1 64,mark 68 1 97,mark 70 1 64,
   mark 72 1 93,mark 74 1 73,mark 38 2 53,mark 40 2 38,
   mark 42 2 49,mark 44 2 61,mark 46 2 42,mark 48 2 58,
   mark 30 3 30,mark 32 3 46,mark 34 3 34,mark 36 3 34,
   mark 24 4 24,mark 26 4 31,mark 28 4 29,mark 30 4 3,
   mark 24 5 1,pin 225 5 257]
theorem band25 : FiniteCuts19227.Band 25 25 1800 1899 :=
  bands (h:=1860) rows25 [15,16,17,18,19,20,21,22,23,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74]
    663 288 [1800,1801,1803,1806,1809,1813,1818,1826,1836,1848,1862,1878,1896,1899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows26 : List Row :=
  [mark 48 1 7,mark 50 1 61,mark 52 1 54,mark 54 1 69,
   mark 56 1 62,mark 58 1 62,mark 60 1 70,mark 62 1 89,
   mark 64 1 65,mark 66 1 64,mark 68 1 97,mark 70 1 64,
   mark 72 1 93,mark 74 1 43,mark 38 2 31,mark 40 2 38,
   mark 42 2 49,mark 44 2 61,mark 46 2 42,mark 48 2 54,
   mark 30 3 5,mark 32 3 46,mark 34 3 34,mark 36 3 34,
   mark 38 3 22,mark 26 4 22,mark 28 4 29,mark 30 4 28,
   mark 24 5 4,mark 26 5 9,pin 225 5 226]
theorem band26 : FiniteCuts19227.Band 26 26 1800 1899 :=
  bands (h:=1800) rows26 [15,16,17,18,19,20,21,22,23,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74]
    692 254 [1800,1802,1804,1806,1808,1811,1816,1821,1827,1834,1842,1850,1860,1872,1886,1899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows27 : List Row :=
  [mark 50 1 54,mark 52 1 54,mark 54 1 69,mark 56 1 62,
   mark 58 1 62,mark 60 1 70,mark 62 1 89,mark 64 1 65,
   mark 66 1 64,mark 68 1 97,mark 70 1 64,mark 72 1 93,
   mark 74 1 19,mark 38 2 30,mark 40 2 38,mark 42 2 49,
   mark 44 2 61,mark 46 2 42,mark 48 2 61,mark 50 2 7,
   mark 32 3 30,mark 34 3 34,mark 36 3 34,mark 38 3 24,
   mark 28 4 29,mark 30 4 33,mark 32 4 17,mark 26 5 14,
   mark 26 6 4,pin 225 5 200]
theorem band27 : FiniteCuts19227.Band 27 27 1800 1899 :=
  bands (h:=1750) rows27 [16,17,18,19,20,21,22,23,24,25,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74]
    715 225 [1800,1802,1805,1808,1812,1817,1823,1829,1836,1845,1854,1864,1876,1890,1899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.CosetWindow
