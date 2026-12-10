module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetInitializeNearWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetCoefficientContextWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction
def nearPorts(side:Bool):List ℕ:=[180000,190453,113707,lowSlotBase side,lowSlotBase side+1,lowSlotBase side+3,lowSlotBase side+4]
structure NearSource {k n r:ℕ}(side:Bool)(x:Fin k→ℂ)(U:Fin k→Fin r→ℂ)(cf:Fin r→ℂ)(z:ℂ)(tgt:Fin n)(floor:ℕ)(a:MachineState):Prop where
  dim:a.indices 180000=n
  rank:a.indices (lowSlotBase side)=r
  target:a.indices 190453=tgt.val
  nspan:a.indices 113707+2*n≤floor
  pspan:a.indices (lowSlotBase side+3)+2*k≤floor
  uspan:a.indices (lowSlotBase side+1)+2*(k*r)≤floor
  hspan:a.indices (lowSlotBase side+4)+2*(r*n)≤floor
  zword:NLAPolynomialDegree.readComplex a.memory (a.indices 113707) tgt.val=z
  poles:∀ i:Fin k,NLAPolynomialDegree.readComplex a.memory (a.indices (lowSlotBase side+3)) i.val=x i
  rows:∀ (i:Fin k)(j:Fin r),NLAPolynomialDegree.readComplex a.memory (a.indices (lowSlotBase side+1)) (i.val*r+j.val)=U i j
  coefficients:∀j:Fin r,NLAPolynomialDegree.readComplex a.memory (a.indices (lowSlotBase side+4)) (j.val*n+tgt.val)=cf j
theorem NearSource.move {k n r floor:ℕ}{side:Bool}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}{cf:Fin r→ℂ}{z:ℂ}{tgt:Fin n}{a f:MachineState}
    (v:NearSource side x U cf z tgt floor a)(ix:∀j,j∈nearPorts side → f.indices j=a.indices j)
    (mem:∀y,y<floor → f.memory y=a.memory y):NearSource side x U cf z tgt floor f:=by
  have ptr:∀j,j∈nearPorts side → f.indices j=a.indices j:=ix
  have np:=ptr 113707 (by cases side <;>decide)
  have pp:=ptr (lowSlotBase side+3) (by cases side <;>decide)
  have up:=ptr (lowSlotBase side+1) (by cases side <;>decide)
  have hp:=ptr (lowSlotBase side+4) (by cases side <;>decide)
  refine ⟨(ix _ (by cases side <;>decide)).trans v.dim,(ix _ (by cases side <;>decide)).trans v.rank,(ix _ (by cases side <;>decide)).trans v.target,
    np.symm ▸ v.nspan,pp.symm ▸ v.pspan,up.symm ▸ v.uspan,hp.symm ▸ v.hspan,?_,?_,?_,?_⟩
  · rw [np,read_below floor _ _ (by have:=v.nspan;have:=tgt.isLt;omega) mem];exact v.zword
  · intro i;rw [pp,read_below floor _ _ (by have:=v.pspan;have:=i.isLt;omega) mem];exact v.poles i
  · intro i j;have lim:=Nat.mul_le_mul_right r i.isLt;rw [Nat.succ_mul] at lim
    rw [up,read_below floor _ _ (by have:=v.uspan;have:=j.isLt;omega) mem];exact v.rows i j
  · intro j;have lim:=Nat.mul_le_mul_right n j.isLt;rw [Nat.succ_mul] at lim
    rw [hp,read_below floor _ _ (by have:=v.hspan;have:=tgt.isLt;omega) mem];exact v.coefficients j
def singletonCoefficient {k r:ℕ}(x:Fin k→ℂ)(U:Fin k→Fin r→ℂ)(cf:Fin r→ℂ)(z:ℂ)(i:Fin k):ℂ:=(∑j:Fin r,U i j*cf j)/(z-x i)
theorem source_near_value {k n r floor:ℕ}{side:Bool}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}{cf:Fin r→ℂ}{z:ℂ}{tgt:Fin n}{a:MachineState}
    (v:NearSource side x U cf z tgt floor a)(i:Fin k)(hit:a.indices 190566=i.val):
    nearValue side a n r tgt.val i.val=singletonCoefficient x U cf (if side then star z else z) i:=by
  have node:targetNode side a=(if side then star z else z):=by unfold targetNode;rw [v.target,v.zword]
  have pole:localPole side a=x i:=by unfold localPole;rw [hit,v.poles]
  unfold nearValue singletonCoefficient;rw [node,pole,Finset.sum_range]
  apply congrArg (·/((if side then star z else z)-x i))
  apply Finset.sum_congr rfl;intro j _;
  change NLAPolynomialDegree.readComplex a.memory (a.indices (lowSlotBase side+1)) (i.val*r+j.val)*
    NLAPolynomialDegree.readComplex a.memory (a.indices (lowSlotBase side+4)) (j.val*n+tgt.val)=_
  rw [v.rows,v.coefficients]
end NLARootBatch.LocalTarget
end
