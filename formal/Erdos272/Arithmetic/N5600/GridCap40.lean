module

public import Erdos272.Counting.N5600.GridTree

@[expose] public section
namespace JSP233.GridWindow
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

theorem cost30 : certify 30 325=true := by decide +kernel
theorem cost35 : certify 35 388=true := by decide +kernel
theorem cost40 : certify 40 470=true := by decide +kernel

end JSP233.GridWindow
