module

public import Erdos272.Counting.N5600.GridTree

@[expose] public section
namespace JSP233.GridWindow
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

theorem cost45 : certify 45 542=true := by decide +kernel
theorem cost50 : certify 50 606=true := by decide +kernel
theorem cost55 : certify 55 650=true := by decide +kernel

end JSP233.GridWindow
