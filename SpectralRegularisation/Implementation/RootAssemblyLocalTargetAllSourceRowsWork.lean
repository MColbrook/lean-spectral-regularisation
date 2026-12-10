module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetTrueNearSourceWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSourcePathWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSideBanksWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction
structure AllTargetSource {k n r:ℕ}(side:Bool)(x:Fin k→ℂ)(U:Fin k→Fin r→ℂ)(cf:Fin n→Fin r→ℂ)
    (z:Fin n→ℂ)(floor:ℕ)(a:MachineState):Prop where
  dim:a.indices 180000=n
  rank:a.indices (lowSlotBase side)=r
  nspan:a.indices 113707+2*n≤floor
  pspan:a.indices (lowSlotBase side+3)+2*k≤floor
  uspan:a.indices (lowSlotBase side+1)+2*(k*r)≤floor
  hspan:a.indices (lowSlotBase side+4)+2*(r*n)≤floor
  nodes:∀i:Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices 113707) i.val=z i
  poles:∀i:Fin k,NLAPolynomialDegree.readComplex a.memory (a.indices (lowSlotBase side+3)) i.val=x i
  rows:∀(i:Fin k)(j:Fin r),NLAPolynomialDegree.readComplex a.memory (a.indices (lowSlotBase side+1)) (i.val*r+j.val)=U i j
  coefficients:∀(tgt:Fin n)(j:Fin r),NLAPolynomialDegree.readComplex a.memory (a.indices (lowSlotBase side+4)) (j.val*n+tgt.val)=cf tgt j
theorem AllTargetSource.atTarget {k n r floor:ℕ}{side:Bool}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}{cf:Fin n→Fin r→ℂ}
    {z:Fin n→ℂ}{a:MachineState}(v:AllTargetSource side x U cf z floor a)(i:Fin n)(rank:a.indices 190453=i.val):
    NearSource side x U (cf i) (z i) i floor a:=
  ⟨v.dim,v.rank,rank,v.nspan,v.pspan,v.uspan,v.hspan,v.nodes i,v.poles,v.rows,v.coefficients i⟩
def allSourcePorts(side:Bool):List ℕ:=[180000,113707,lowSlotBase side,lowSlotBase side+1,lowSlotBase side+3,lowSlotBase side+4]
theorem AllTargetSource.move {k n r floor:ℕ}{side:Bool}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}{cf:Fin n→Fin r→ℂ}
    {z:Fin n→ℂ}{a f:MachineState}(v:AllTargetSource side x U cf z floor a)
    (ix:∀j,j∈allSourcePorts side → f.indices j=a.indices j)(mem:∀y,y<floor → f.memory y=a.memory y):
    AllTargetSource side x U cf z floor f:=by
  have np:=ix 113707 (by cases side <;>decide)
  have pp:=ix (lowSlotBase side+3) (by cases side <;>decide)
  have up:=ix (lowSlotBase side+1) (by cases side <;>decide)
  have hp:=ix (lowSlotBase side+4) (by cases side <;>decide)
  refine ⟨(ix _ (by cases side <;>decide)).trans v.dim,(ix _ (by cases side <;>decide)).trans v.rank,
    np.symm ▸ v.nspan,pp.symm ▸ v.pspan,up.symm ▸ v.uspan,hp.symm ▸ v.hspan,?_,?_,?_,?_⟩
  · intro i;rw [np,read_below floor _ _ (by have:=v.nspan;have:=i.isLt;omega) mem];exact v.nodes i
  · intro i;rw [pp,read_below floor _ _ (by have:=v.pspan;have:=i.isLt;omega) mem];exact v.poles i
  · intro i j;have top:=Nat.mul_le_mul_right r i.isLt;rw [Nat.succ_mul] at top
    rw [up,read_below floor _ _ (by have:=v.uspan;have:=j.isLt;omega) mem];exact v.rows i j
  · intro i j;have top:=Nat.mul_le_mul_right n j.isLt;rw [Nat.succ_mul] at top
    rw [hp,read_below floor _ _ (by have:=v.hspan;have:=i.isLt;omega) mem];exact v.coefficients i j
end NLARootBatch.LocalTarget
end
