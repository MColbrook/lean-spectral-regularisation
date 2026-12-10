module

public import SpectralRegularisation.Implementation.RootBatchFactorDirectoryAddressFrameWork
public import SpectralRegularisation.Implementation.RootBatchStaticRWordsAboveDescriptorWork
public import SpectralRegularisation.Implementation.RootBatchStaticQWordsAboveDescriptorWork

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

theorem ReferenceFactorDirectory.above_lower_writes {n:ℕ}{levels:Fin n→ℕ}{X W Q R U V:CMatrix n}{s f:MachineState}
    {q:Bool→ℕ→ℕ}{raw:Bool→ℕ→ℕ→ℂ}(h:ReferenceFactorDirectory levels X W s Q R U V q raw)
    (ports:∀i∈factorAddressPorts,f.indices i=s.indices i)(up:s.indices 31≤f.indices 31)
    (frame:∀x,s.indices 183040≤x → x<s.indices 31 → (∀(side:Bool)(g:Fin (groupCount (orderedLevel levels))) i,isThinOffset i →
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
  have mask (x:ℕ)(low:s.indices 183040≤x)(lt:x<s.indices 31)(clear:∀ side:Bool,x<s.indices (descriptorArenaPort side) ∨ s.indices (descriptorArenaPort side)+21*N≤x):f.memory x=s.memory x:=by
    apply frame x low lt
    intro side g i hi
    have margin:=clear side;have bound:=thin_offset_lt hi;have room:g.val<N:=g.isLt
    cases side <;> simp only [descriptorArenaPort,Bool.false_eq_true,if_false,if_true] at margin ⊢ <;> omega
  refine ⟨h.right,h.left,?_,?_,h.basis,h.unused,cn.trans h.count,(ports _ (by decide)).trans h.dimension,?_,?_,?_,
    fl.symm ▸ h.frontier.trans up,?_⟩
  · intro side g;rw [ds,fl]
    have old:=h.panels side g
    cases side
    · exact cached_r_after_lower_and_thin_writes lev endR endL h.frontier up frame false _ g old
    · exact cached_r_after_lower_and_thin_writes lev endR endL h.frontier up frame true _ g old
  · intro side;rw [addr,fl]
    apply lower_and_group_writes_preserve_q side _ h.frontier count split (h.tails side) (h.tailLives side) _ mask
    intro b;rw [←count];exact h.fresh side b
  · rw [ports _ (by decide),ports _ (by decide),cn];exact h.separated
  · rw [ports _ (by decide),ports _ (by decide)];exact h.metadata
  · intro side;rw [addr,fl];exact h.tailLives side
  · intro side b;rw [ports _ (by decide),cn];exact h.fresh side b
end NLARootBatch.ReferenceStarter
end
