module

public import SpectralRegularisation.Implementation.RootAssemblyQRActualSortedFactorizationWork
public import SpectralRegularisation.Implementation.RootAssemblyQRStoredBothFactorsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.Packed
  NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator InnerProduct BigOperators

/-- Recover the allocation interval discarded by the older numerical QR
interface. This reuses the existing observed loader and traversal proofs;
trace uniqueness identifies the supplied execution. -/
theorem sorted_dense_allocator_bounds {p:Parameters} {A base:CMatrix p.n} {k frozen:ℕ}
    {original ready flagState:MachineState}
    (obs:RoundObservation p A base k original ready flagState) (flag:flagState.indices 114016=2)
    (left:Bool) (s:MachineState) (pc:s.pc=0) (dimension:s.indices 0=p.n)
    (view:SourceView p.n (fun i:Fin p.n=>recordLevel p.L (weight ready i))
      (physicalX p.n original) (physicalW p.n original) (physicalValues p.n original) frozen s)
    {ticks:ℕ} {h:MachineState} (actual:execute (sortedFactorization left) ticks s=some h)
    (stop:Halted (sortedFactorization left) h) :
    s.indices 31≤h.indices 178110 ∧ s.indices 31≤h.indices 178111 ∧
      h.indices 178111+2*(p.n*p.n)≤h.indices 31 := by
  let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
  let level:=orderedLevel levels
  let x:=fun i=>observedSource left (physicalX p.n original) (physicalW p.n original) (sortedPermutation levels i)
  let X:=physicalX p.n original
  let W:=physicalW p.n original
  let poles:=physicalValues p.n original
  let dual:=fun i=>observedDual left X W (sortedPermutation levels i)
  let recorded:=RecordedSource levels X W poles frozen (s.indices 31) s.memory
  obtain ⟨t,g,init,hh,setup,head⟩:=recorded_qr_start levels X W poles s pc view dimension
  have stable:=recorded_source_stable levels X W poles view.live s.memory
  have beginQR:=qr_head_pc stable head 0
  have load:=actual_recorded_loader (packed:=s.indices 31) (frozen:=frozen) left levels X W poles s.memory
  obtain ⟨bio,_,orthogonal,normalized,_⟩:=observed_sorted_qr_columns obs flag left
  obtain ⟨mass,budget,read⟩:=sorted_rate_inputs obs flag
  have desc:Antitone level:=ordered_level_antitone levels
  let cost:=referenceLoadTime levels W
  obtain ⟨u,f,Q,R,run,done,price,cert,unit,finished⟩:=run_physical_qr_traversal x dual level
    desc bio orthogonal normalized budget (columnProgram left) cost recorded stable load {g with pc:=0} rfl beginQR
  have combined:=execute_sequence initializePhysicalQR (qrTraversal (columnProgram left)) s g f t u init hh run
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ actual combined stop (halted_sequence _ _ _ done)).2
  rw [eq]
  have above:=finished.above
  have separate:=finished.dense.separate
  have live:=finished.dense.live
  change s.indices 31≤f.indices 178110 ∧ s.indices 31≤f.indices 178111 ∧
    f.indices 178111+2*(p.n*p.n)≤f.indices 31
  refine ⟨by omega,by omega,?_⟩
  simpa only [denseSize,Nat.mul_assoc] using live

theorem both_sorted_dense_allocator_bounds {p:Parameters} {A base:CMatrix p.n} {k frozen:ℕ}
    {original ready flagState:MachineState}
    (obs:RoundObservation p A base k original ready flagState) (flag:flagState.indices 114016=2)
    (s:MachineState) (pc:s.pc=0) (dimension:s.indices 0=p.n)
    (view:SourceView p.n (fun i:Fin p.n=>recordLevel p.L (weight ready i))
      (physicalX p.n original) (physicalW p.n original) (physicalValues p.n original) frozen s)
    {ticks:ℕ} {h:MachineState} (actual:execute bothSortedFactors ticks s=some h)
    (stop:Halted bothSortedFactors h) :
    s.indices 31≤h.indices 178241 ∧ s.indices 31≤h.indices 178111 ∧
      h.indices 178241+2*(p.n*p.n)≤h.indices 31 ∧ h.indices 178111+2*(p.n*p.n)≤h.indices 31 := by
  obtain ⟨t,a,Q,R,right,hright,one,cert,unit,den,words,src,dim,_,firstEnd⟩:=
    factor_actual_sorted_reference obs flag false s pc dimension view
  let reset:MachineState:={a with pc:=0}
  let z:MachineState:={savedRight reset with pc:=0}
  have move:=save_right_factor_addresses reset rfl
  have src0:=src.transport (g:=reset) src.live (fun _ _=>rfl) (fun _ _=>rfl)
  have src1:=(routing_keeps_source src0).2
  have src2:=src1.transport (g:=z) src1.live (fun _ _=>rfl) (fun _ _=>rfl)
  have dn:z.indices 0=p.n:=by simpa [z,savedRight,reset] using dim
  obtain ⟨u,g,U,V,left,hleft,two,cert',unit',den',mem,src',_,_,endG⟩:=
    factor_actual_sorted_reference obs flag true z rfl dn src2
  have high:=sorted_factorization_high_ports true left
  have rp:g.indices 178241=a.indices 178111:=(high _ (by decide)).trans (by simp [z,savedRight,reset])
  have frontier:z.indices 31=a.indices 31:=by simp [z,savedRight,reset]
  have rb:=sorted_dense_allocator_bounds obs flag false s pc dimension view right hright
  have lb:=sorted_dense_allocator_bounds obs flag true z rfl dn src2 left hleft
  have seq:=execute_sequence storeRightFactorAddresses (sortedFactorization true) reset (savedRight reset) g 4 u move.1 move.2 left
  have hd:=halted_sequence storeRightFactorAddresses (sortedFactorization true) g hleft
  let mid:=relocateState storeRightFactorAddresses.length g
  have combined:=execute_sequence (sortedFactorization false) _ s a mid t (4+1+u) right hright seq
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ actual combined stop (halted_sequence _ _ _ hd)).2
  rw [eq]
  change s.indices 31≤g.indices 178241 ∧ s.indices 31≤g.indices 178111 ∧
    g.indices 178241+2*(p.n*p.n)≤g.indices 31 ∧ g.indices 178111+2*(p.n*p.n)≤g.indices 31
  rw [rp]
  exact ⟨rb.2.1,firstEnd.trans (frontier ▸ lb.2.1),rb.2.2.trans (frontier ▸ endG),lb.2.2⟩
#print axioms sorted_dense_allocator_bounds
#print axioms both_sorted_dense_allocator_bounds
end NLARootMixedQR
end
