module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedSourceCacheWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedColumnWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
  NLARootBatch.ReferencePrecisionMachine NLARootBatch.ReferencePrecision NLARootRecurrentSelector
  NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups

def firstColumnArgs : Program := [.indexLiteral 178101 0 1,.indexAdd 178100 0 178101 2,.halt]
def firstState (a:MachineState) : MachineState := {a with pc:=2, indices:=Function.update (Function.update a.indices 178101 0) 178100 (a.indices 0)}
def firstSourceProgram (left:Bool) := sequenceProgram tableAndSort (sequenceProgram firstColumnArgs (columnProgram left))
theorem first_args (a:MachineState) (pc:a.pc=0) :
    execute firstColumnArgs 2 a=some (firstState a) ∧ Halted firstColumnArgs (firstState a) := by
  exact ⟨by simp [execute,step,firstColumnArgs,firstState,pc],rfl⟩

/-- Genuine stopped ordinary selector to the first complete sorted QR
source. No external bit, reference permutation, pole, norm or array content
is assumed; all are obtained from that same execution. -/
theorem first_source_from_batch_exit {p:Parameters} {A base:CMatrix p.n} {j v:ℕ}
    {b ready selected:MachineState} (obs:RoundObservation p A base j b ready selected)
    (controls:RoundControls p b) (scan:execute secondSelector v {b with pc:=0}=some selected)
    (halt:Halted secondSelector selected) (flag:selected.indices 114016=2) (left:Bool) :
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let i:Fin p.n:=⟨0,by have := p.order;omega⟩
    let orig:=sortedPermutation levels i
    let bits:=2^orderedLevel levels i
    let w:=rowLength (physicalW p.n b) orig
    ∃ (t u : ℕ) (bound output:MachineState),
      execute (firstSourceProgram left) (t+1+(2+1+u)) {selected with pc:=0}=some output ∧
      Halted (firstSourceProgram left) output ∧ Column left levels bound i output ∧
      physicalX p.n bound=physicalX p.n b ∧ physicalW p.n bound=physicalW p.n b ∧
      physicalValues p.n bound=physicalValues p.n b ∧
      t≤24+982*p.n*p.L+Nat.clog 2 p.n*(64*p.n+7) ∧
      u≤136+83*p.n+3*NLARootRealDyadicCount.ceiling w+11*(Nat.clog 2 (orig.val+1)+Nat.clog 2 (bits+1)) := by
  intro levels i orig bits w
  obtain ⟨t,s,ex,hx,rows,_,top,mem,clock,_⟩:=sort_from_batch_exit obs flag (rescan_parameter_words controls scan).2
  have ss:=sorted_actual_squares obs scan halt ex top mem
  obtain ⟨right,leftSpace⟩:=sorted_column_space obs ex top mem
  obtain ⟨X,W,node⟩:=sorted_original_sources obs ex top mem
  have dim: s.indices 0=p.n:=((sorted_source_frame ex top mem).ports 0 (by decide)).trans
    (obs.result.cache.stable.dimension.trans obs.scan_dimension)
  let a:MachineState:={s with pc:=0}
  let c:MachineState:={firstState a with pc:=0}
  have setup:=first_args a rfl
  have cap (k:Fin p.n) : c.memory (c.indices 114003+2*k.val)=(rowLength (physicalW p.n c) k)^2 := by
    change s.memory (s.indices 114003+2*k.val)=(rowLength (physicalW p.n s) k)^2
    rw [W];exact ss.2 k
  obtain ⟨u,g,eg,hg,cu,col⟩:=column_from_sorted left levels c rfl rows i rfl dim right leftSpace cap
  have tail:=execute_sequence _ _ _ _ _ _ _ setup.1 setup.2 eg
  have hd:=halted_sequence firstColumnArgs (columnProgram left) _ hg
  change u≤136+83*p.n+3*NLARootRealDyadicCount.ceiling (rowLength (physicalW p.n s) orig)+
    11*(Nat.clog 2 (orig.val+1)+Nat.clog 2 (bits+1)) at cu
  rw [W] at cu
  exact ⟨t,u,c,_,execute_sequence _ _ _ _ _ _ _ ex hx tail,halted_sequence _ _ _ hd,⟨col.dimension,col.rank,col.bits,col.destination,col.span,col.words,col.pole,col.prefix_memory⟩,X,W,node,clock,cu⟩
end NLARootBatch.ReferenceTransport
end
