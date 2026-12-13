module

public import Erdos272.Retention.N750.SpanDensity

@[expose] public section
namespace JSP233.SpanWeights
open SpanDensity SpanSquare
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem start : Stage 11 (65/1000) (85758209/153679680) (787/100) (28107/100) := by
  refine .inr ⟨by decide,_,.inr (.inl ⟨rfl,rfl⟩),.inr ⟨by decide,25/1000,12/1000,
    (by simpa only [zero_div] using ReachExterior.third11_0),ReachExterior.third11_45,
    ⟨83/100,14279/1000,13269/1000,?_⟩,⟨91/100,14587/1000,13727/1000,?_⟩,⟨15371/1000,.inl ?_⟩,⟨16917/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,SpanSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem seven : Stage 11 (66/1000) (85758209/153679680) (787/100) (27094/100) := by
  refine .inr ⟨by decide,_,.inr (.inl ⟨rfl,rfl⟩),.inr ⟨by decide,25/1000,12/1000,
    (by simpa only [zero_div] using ReachExterior.third11_0),ReachExterior.third11_45,
    ⟨81/100,14270/1000,13541/1000,?_⟩,⟨89/100,14577/1000,13950/1000,?_⟩,⟨15348/1000,.inl ?_⟩,⟨16895/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,SpanSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem six : Stage 6 (67/1000) (61/144+1/25+1/36) (787/100) (23197/100) := by
  refine .inr ⟨by decide,_,.inr (.inr ⟨rfl,rfl⟩),.inr ⟨by decide,34/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third6_0),(by convert ReachExterior.third6_70 using 1; norm_num),
    ⟨81/100,11505/1000,10566/1000,?_⟩,⟨88/100,11734/1000,10853/1000,?_⟩,⟨11762/1000,.inl ?_⟩,⟨12691/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,SpanSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem four : Stage 4 (0/1000) (61/144) (787/100) (20670/100) := by
  refine .inr ⟨by decide,_,.inl Dual1310Window.four,.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third4_0),(by convert ReachExterior.third4_70 using 1; norm_num),
    ⟨84/100,10417/1000,9426/1000,?_⟩,⟨88/100,10124/1000,9382/1000,?_⟩,⟨11733/1000,.inl ?_⟩,⟨12593/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,SpanSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem three : Stage 3 (0/1000) (13/36) (787/100) (17259/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third3_0),(by convert ReachExterior.third3_120 using 1; norm_num),
    ⟨81/100,8452/1000,7666/1000,?_⟩,⟨86/100,8665/1000,7798/1000,?_⟩,⟨8617/1000,.inl ?_⟩,⟨9271/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,SpanSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem bridge : Stage 3 (0/1000) (13/36) (596/100) (14930/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inr ⟨by decide,56/1000,22/1000,
    (by simpa only [zero_div] using ReachExterior.third3_0),(by convert ReachExterior.third3_120 using 1; norm_num),
    ⟨80/100,8483/1000,7813/1000,?_⟩,⟨85/100,8646/1000,7938/1000,?_⟩,⟨8667/1000,.inl ?_⟩,⟨9321/1000,.inl ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,SpanSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem two : Stage 2 (0/1000) (1/4) (449/100) (11471/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨80/100,7311/1000,6570/1000,?_⟩,⟨7810/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,SpanSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem twice : Stage 2 (0/1000) (1/4) (306/100) (9810/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨79/100,7235/1000,6666/1000,?_⟩,⟨7858/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,SpanSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem third : Stage 2 (0/1000) (1/4) (255/100) (9247/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨79/100,7242/1000,6675/1000,?_⟩,⟨7878/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,SpanSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem last : Stage 2 (0/1000) (1/4) (240/100) (9092/100) := by
  refine .inr ⟨by decide,_,.inl (Dual1310Window.three (by decide)),.inl ⟨⟨79/100,7244/1000,6678/1000,?_⟩,⟨7885/1000,.inr ?_⟩⟩⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,SpanSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem unit : Stage 1 (0/1000) (0) (236/100) (6943/100) := by
  refine .inl ⟨76/100,5025/1000,4577/1000,?_⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,SpanSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

theorem finish : Stage 1 (0/1000) (0) (188/100) (6464/100) := by
  refine .inl ⟨75/100,4939/1000,4600/1000,?_⟩
  all_goals norm_num [Split,Fits,border,fixed,excess,Endpoint,OK,ChainHead.left,ChainHead.right,ChainHead.factor,ChainDivisor.gain,X,Y,V,cost,SpanSquare.slope,rate,ReachExterior.tax,Dual1310Window.loss]

end JSP233.SpanWeights
