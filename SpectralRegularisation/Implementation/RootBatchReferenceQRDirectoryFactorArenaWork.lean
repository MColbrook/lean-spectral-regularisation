module

public import SpectralRegularisation.Implementation.RootAssemblyQRDirectoryStoredBanksWork
public import SpectralRegularisation.Implementation.RootBatchReferenceQRBothFactorArenaWork
public import SpectralRegularisation.Implementation.RootAssemblyQRStoredBothFactorsWork
public import SpectralRegularisation.Implementation.RootAssemblyQRDirectoryBothFactorsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedDirectoryFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 70000
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.Packed
  NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator InnerProduct

theorem stored_banks_after_directory_with_arena {p:Parameters} {A base:CMatrix p.n} {k dest:ℕ} {original ready flagState:MachineState}
    (obs:RoundObservation p A base k original ready flagState) (flag:flagState.indices 114016=2)
    (s:MachineState) (pc:s.pc=0) (initialMem:ℕ→ℝ)
    (view:SourceView p.n (fun i:Fin p.n=>recordLevel p.L (weight ready i)) (physicalX p.n original) (physicalW p.n original)
      (physicalValues p.n original) dest s)
    (dir:DirectoryComplete (orderedLevel (fun i:Fin p.n=>recordLevel p.L (weight ready i))) dest (dest+5*p.n) initialMem s)
    (pointer:s.indices 180013=dest):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let bits:=fun i=>2^orderedLevel levels i
    let x:=fun side i=>observedSource side (physicalX p.n original) (physicalW p.n original) (sortedPermutation levels i)
    ∃ (t:ℕ) (f:MachineState) (Q R U V:CMatrix p.n),execute factorDirectory t s=some f ∧ Halted factorDirectory f ∧
      t≤160000000*p.n^2*p.L+9 ∧ QRPrefix le_rfl (x false) bits Q R ∧ QRPrefix le_rfl (x true) bits U V ∧
      UnitColumns Q ∧ UnitColumns U ∧ (∀ i j:Fin p.n,bankEntry f 178240 p.n j.val i.val=Q i j) ∧
      (∀ i j:Fin p.n,bankEntry f 178241 p.n j.val i.val=R i j) ∧ DenseFactors U V f ∧
      f.indices 180013=dest ∧ f.indices 180012=NLARootBatch.OccupiedGroups.groupCount (orderedLevel levels) ∧ f.indices 114352=s.indices 114352 ∧
      SourceView p.n levels (physicalX p.n original) (physicalW p.n original) (physicalValues p.n original) dest f ∧ (∀ j,StoredRun (orderedLevel levels) dest j f.memory) ∧
      (∀ addr:ℕ,addr<s.indices 31 → f.memory addr=s.memory addr) ∧
      f.indices 178240+denseSize p.n≤f.indices 178241 ∧ f.indices 178241+denseSize p.n≤f.indices 31 ∧ s.indices 31≤f.indices 31 ∧ f.indices 180000=p.n ∧ f.indices 31≤s.indices 31+200*(p.n+1)^3:=by
  intro levels bits x
  let a:=routedDimension s
  let z:MachineState:={a with pc:=0}
  obtain ⟨route,hr⟩:=route_directory_dimension s pc
  have d:z.indices 0=p.n:=by simpa [z,a,routedDimension] using dir.cursor
  have v:=(routing_keeps_source view).1
  have readyZ:=v.transport (g:=z) v.live (fun _ _=>rfl) (fun _ _=>rfl)
  obtain ⟨t,g,Q,R,U,V,run,halt,price,q,r,unit,unit',qw,rwds,dense,mem,source,qspan,rspan,endG,area⟩:=both_actual_sorted_banks_with_arena obs flag z rfl d readyZ
  let out:=relocateState useDirectoryDimension.length g
  have keep (addr:ℕ) (h:addr<s.indices 31):out.memory addr=s.memory addr:=mem addr (by simpa [z,a,routedDimension] using h)
  have frame:QRTableFrame g out:=⟨le_rfl,fun _ _=>rfl,fun _ _ _ _ _=>rfl,fun _ _=>rfl⟩
  have finalDim:g.indices 180000=z.indices 180000:=execute_keeps_index _ _ _ _ _ (by unfold programKeepsIndex;decide +kernel) run
  have ptr:g.indices 180013=z.indices 180013:=execute_keeps_index _ _ _ _ _ (by unfold programKeepsIndex;decide +kernel) run
  have count:g.indices 180012=z.indices 180012:=execute_keeps_index _ _ _ _ _ (by unfold programKeepsIndex;decide +kernel) run
  have table:g.indices 114352=z.indices 114352:=execute_keeps_index _ _ _ _ _ (by unfold programKeepsIndex;decide +kernel) run
  exact ⟨_,out,Q,R,U,V,execute_sequence _ _ s a g 2 t route hr run,halted_sequence _ _ _ halt,by omega,q,r,unit,unit',qw,rwds,
    dense_factors_transport dense frame,ptr.trans (by simpa [z,a,routedDimension] using pointer),
    count.trans (by simpa [z,a,routedDimension] using dir.count),table.trans (by simp [z,a,routedDimension]),
    source.transport source.live (fun _ _=>rfl) (fun _ _=>rfl),directory_rows_after_prefix dir dir.frontier.ge keep,keep,qspan,rspan,by change s.indices 31≤g.indices 31;simpa [z,a,routedDimension] using endG,
    finalDim.trans (by simpa [z,a,routedDimension] using dir.cursor),show g.indices 31≤_ by simpa [z,a,routedDimension] using area⟩
end NLARootMixedQR
end
