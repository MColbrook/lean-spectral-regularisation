module

public import SpectralRegularisation.Implementation.RootBatchRecurrentThinSetupPortsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRSurvivesThinWork
public import SpectralRegularisation.Implementation.RootAssemblyReachedGroupSourceDataWork
public import SpectralRegularisation.Implementation.RootAssemblyQGroupWriteTransportWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
 NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.Packed
 NLAIndividualReferenceSelector NLARootMixedQR NLARootBatch.TriangularPreparation NLARootBatch.OccupiedGroups
 NLARootBatch.GroupDriver NLARootBatch.FinalQ NLAResolventTrueVectors
open scoped Matrix.Norms.L2Operator InnerProduct
structure ReferenceFactorDirectory {n:ℕ}(levels:Fin n→ℕ)(X W:CMatrix n)(s:MachineState)
    (Q R U V:CMatrix n)(q:Bool→ℕ→ℕ)(raw:Bool→ℕ→ℕ→ℂ):Prop where
  right:QRPrefix le_rfl (fun i=>observedSource false X W (sortedPermutation levels i)) (fun i=>2^orderedLevel levels i) Q R
  left:QRPrefix le_rfl (fun i=>observedSource true X W (sortedPermutation levels i)) (fun i=>2^orderedLevel levels i) U V
  panels:∀side (g:Fin (groupCount (orderedLevel levels))),cachedR (orderedLevel levels) (extendR (if side then V else R)) g
    (s.indices 183049) (s.indices 31) (s.indices (descriptorArenaPort side)) s.memory
  tails:∀side,FinalQRecord n (finalBits n) (tailAddress side s) (s.indices 183049) s.memory (q side)
    (fun b i j=>complexPlane b (raw side i j))
  basis:∀side,finalBasisMatrix n (fun b i j=>complexPlane b (raw side i j))=if side then U else Q
  unused:∀side,∀k,7≤k → q side k=0
  count:s.indices 180012=groupCount (orderedLevel levels)
  dimension:s.indices 178100=n
  separated:s.indices 183041=s.indices 183040+21*(s.indices 180012+1)
  metadata:s.indices 180013+5*n≤s.indices 183040
  tailLives:∀side,tailAddress side s+21≤s.indices 183049
  frontier:s.indices 183049≤s.indices 31
  fresh:∀side b:Bool,s.indices 183040+42*(s.indices 180012+1)≤q side (if b then 4 else 3) ∧
    s.indices 183040+42*(s.indices 180012+1)≤q side (if b then 6 else 5)
theorem ReferenceFactorDirectory.thin_frame {n:ℕ}{levels:Fin n→ℕ}{X W Q R U V:CMatrix n}{s f:MachineState}
    {q:Bool→ℕ→ℕ}{raw:Bool→ℕ→ℕ→ℂ}(h:ReferenceFactorDirectory levels X W s Q R U V q raw)
    (ports:∀i∈staticSweepPorts,f.indices i=s.indices i)(up:s.indices 31≤f.indices 31)
    (frame:∀x,x<s.indices 31 → (∀(side:Bool)(g:Fin (groupCount (orderedLevel levels))) i,isThinOffset i →
      x≠(if side then s.indices 183041 else s.indices 183040)+21*g.val+i) → f.memory x=s.memory x):
    ReferenceFactorDirectory levels X W f Q R U V q raw:=by
  let lev:=orderedLevel levels
  let N:=groupCount lev
  have count:s.indices 180012=N:=h.count
  have split:s.indices 183041=s.indices 183040+21*(N+1):=by rw [h.separated,count]
  have endR:s.indices 183040+21*N≤s.indices 183041:=by omega
  have ll:=h.tailLives true
  change s.indices 183041+21*s.indices 180012+21≤s.indices 183049 at ll
  have endL:s.indices 183041+21*N≤s.indices 183049:=by omega
  have ds(side:Bool):f.indices (descriptorArenaPort side)=s.indices (descriptorArenaPort side):=ports _ (by cases side <;> decide)
  have cn:=ports 180012 (by decide)
  have fl:=ports 183049 (by decide)
  have addr(side:Bool):tailAddress side f=tailAddress side s:=by unfold tailAddress;rw [ds,cn]
  have mask (x:ℕ)(lt:x<s.indices 31)(clear:∀ side:Bool,x<s.indices (descriptorArenaPort side) ∨ s.indices (descriptorArenaPort side)+21*N≤x):f.memory x=s.memory x:=by
    apply frame x lt
    intro side g i hi
    have margin:=clear side;have bound:=thin_offset_lt hi;have room:g.val<N:=g.isLt
    cases side <;> simp only [descriptorArenaPort,Bool.false_eq_true,if_false,if_true] at margin ⊢ <;> omega
  refine ⟨h.right,h.left,?_,?_,h.basis,h.unused,cn.trans h.count,(ports _ (by decide)).trans h.dimension,?_,?_,?_,
    fl.symm ▸ h.frontier.trans up,?_⟩
  · intro side g;rw [ds,fl]
    have old:=h.panels side g
    cases side
    · exact cached_r_after_both_thin lev endR endL h.frontier up frame false _ g old
    · exact cached_r_after_both_thin lev endR endL h.frontier up frame true _ g old
  · intro side;rw [addr,fl]
    apply group_writes_preserve_q side _ h.frontier count split (h.tails side) (h.tailLives side) _ mask
    intro b;rw [←count];exact h.fresh side b
  · rw [ports _ (by decide),ports _ (by decide),cn];exact h.separated
  · rw [ports _ (by decide),ports _ (by decide)];exact h.metadata
  · intro side;rw [addr,fl];exact h.tailLives side
  · intro side b;rw [ports _ (by decide),cn];exact h.fresh side b
end NLARootBatch.ReferenceStarter
end
