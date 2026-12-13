module

public import Erdos272.Retention.N900.ReachDensity

@[expose] public section
namespace JSP233.ReachWeights
open ReachDensity ReachSquare
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem start : Stage 11 (0/1000) (85758209/153679680) (846/100) (33800/100) := by
  refine .inr ⟨by decide,_,.inr (.inl ⟨rfl,rfl⟩),.inr ⟨by decide,25/1000,12/1000,
    (by simpa only [zero_div] using ReachExterior.third11_0),ReachExterior.third11_45,
    ⟨86/100,15361/1000,14881/1000,?_⟩,⟨92/100,16070/1000,15293/1000,?_⟩,⟨15977/1000,.inl ?_⟩,⟨17497/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,CrowdedFee.left,CrowdedFee.right,ReachDivisor.gain,ReachExterior.tax,Dual1310Window.loss]

theorem seven : Stage 11 (46/1000) (85758209/153679680) (846/100) (32400/100) := by
  refine .inr ⟨by decide,_,.inr (.inl ⟨rfl,rfl⟩),.inr ⟨by decide,25/1000,12/1000,
    (by simpa only [zero_div] using ReachExterior.third11_0),ReachExterior.third11_45,
    ⟨80/100,14910/1000,14344/1000,?_⟩,⟨88/100,14910/1000,14367/1000,?_⟩,⟨14910/1000,.inl ?_⟩,⟨16540/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,CrowdedFee.left,CrowdedFee.right,ReachDivisor.gain,ReachExterior.tax,Dual1310Window.loss]

theorem six : Stage 6 (0/1000) (61/144+1/25+1/36) (795/100) (27800/100) := by
  refine .inr ⟨by decide,_,.inr (.inr ⟨rfl,rfl⟩),.inr ⟨by decide,34/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third6_0),(by convert ReachExterior.third6_70 using 1; norm_num),
    ⟨86/100,12965/1000,12025/1000,?_⟩,⟨90/100,13320/1000,12441/1000,?_⟩,⟨12540/1000,.inl ?_⟩,⟨13493/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,CrowdedFee.left,CrowdedFee.right,ReachDivisor.gain,ReachExterior.tax,Dual1310Window.loss]

theorem four : Stage 4 (0/1000) (61/144) (763/100) (24500/100) := by
  refine .inr ⟨by decide,_,.inl Dual1310Window.four,.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third4_0),(by convert ReachExterior.third4_70 using 1; norm_num),
    ⟨83/100,10648/1000,9839/1000,?_⟩,⟨87/100,10383/1000,9582/1000,?_⟩,⟨11620/1000,.inl ?_⟩,⟨12372/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,CrowdedFee.left,CrowdedFee.right,ReachDivisor.gain,ReachExterior.tax,Dual1310Window.loss]

theorem three : Stage 3 (0/1000) (13/36) (755/100) (18900/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third3_0),(by convert ReachExterior.third3_120 using 1; norm_num),
    ⟨81/100,8846/1000,7978/1000,?_⟩,⟨85/100,8867/1000,8055/1000,?_⟩,⟨8847/1000,.inl ?_⟩,⟨9187/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,CrowdedFee.left,CrowdedFee.right,ReachDivisor.gain,ReachExterior.tax,Dual1310Window.loss]

theorem two : Stage 2 (0/1000) (1/4) (496/100) (13950/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨79/100,7662/1000,7055/1000,?_⟩,⟨7846/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,CrowdedFee.left,CrowdedFee.right,ReachDivisor.gain,ReachExterior.tax,Dual1310Window.loss]

theorem twice : Stage 2 (0/1000) (1/4) (309/100) (11610/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨78/100,7658/1000,7220/1000,?_⟩,⟨7912/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,CrowdedFee.left,CrowdedFee.right,ReachDivisor.gain,ReachExterior.tax,Dual1310Window.loss]

theorem third : Stage 2 (0/1000) (1/4) (250/100) (10895/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨78/100,7689/1000,7252/1000,?_⟩,⟨7937/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,CrowdedFee.left,CrowdedFee.right,ReachDivisor.gain,ReachExterior.tax,Dual1310Window.loss]

theorem unit : Stage 1 (0/1000) (0) (234/100) (8500/100) := by
  refine .inl ⟨75/100,5364/1000,4982/1000,?_⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,CrowdedFee.left,CrowdedFee.right,ReachDivisor.gain,ReachExterior.tax,Dual1310Window.loss]

theorem finish : Stage 1 (0/1000) (0) (195/100) (7800/100) := by
  refine .inl ⟨74/100,5291/1000,5017/1000,?_⟩
  all_goals norm_num [Split,Fits,Endpoint,OK,CrowdedFee.left,CrowdedFee.right,ReachDivisor.gain,ReachExterior.tax,Dual1310Window.loss]

end JSP233.ReachWeights
