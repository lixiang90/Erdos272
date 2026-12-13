module

public import Erdos272.Certificates.N1120.JointBands
public import Erdos272.Certificates.N1160.TwinBands

@[expose] public section
namespace JSP233.ReachWindow
open JointWindow (jointBands splitJoint)
open RowWindow (Row)
open Width1360Window (bands splitFees)
open TwinWindow (dualBands splitDual)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows28 : List Row :=
  [mark 41 1 31,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 13,mark 34 2 5,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 41 2 18,mark 29 3 4,mark 31 3 30,
   mark 32 3 16,mark 33 3 19,mark 34 3 11,mark 29 4 25,
   mark 27 5 10,mark 28 5 10,mark 29 5 5,mark 27 6 10,
   mark 26 7 1,pin 225 6 25]
theorem band28 : FiniteCuts19227.Band 28 28 900 949 :=
  bands (h:=1000) rows28 [] [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58]
    28 8 14 667 33 [903,908,913,919,925,932,940,948,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 38 [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37] [38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] <;> decide +kernel) (by decide +kernel)
    (by apply splitFees 919 [903,908,913,919] [925,932,940,948,949] <;> decide +kernel)

private def rows29 : List Row :=
  [mark 41 1 9,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 5,mark 35 2 20,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 41 2 40,mark 31 3 5,mark 32 3 16,
   mark 33 3 19,mark 34 3 15,mark 35 3 9,mark 29 4 21,
   mark 31 4 26,mark 29 5 9,mark 28 6 10,mark 29 6 4,
   mark 27 7 6,pin 225 6 7]
theorem band29 : FiniteCuts19227.Band 29 29 900 949 :=
  bands (h:=1000) rows29 [] [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    29 3 6 819 9 [908,918,929,941,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 38 [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37] [38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel) (by decide +kernel)
    (by decide +kernel)

end JSP233.ReachWindow
