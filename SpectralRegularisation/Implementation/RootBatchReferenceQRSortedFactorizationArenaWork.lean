module

public import SpectralRegularisation.Implementation.RootAssemblyQRActualSortedFactorizationWork
public import SpectralRegularisation.Implementation.RootBatchReferenceQRTraversalArenaWork
public import SpectralRegularisation.Implementation.RootBatchReferenceQRRecordedStartArenaWork
public import SpectralRegularisation.Implementation.RootAssemblyQRRecordedTraversalStartWork
public import SpectralRegularisation.Implementation.RootAssemblyQRTraversalQuadraticWork
public import SpectralRegularisation.Implementation.RootAssemblyQRSortedRatesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.Packed
  NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator InnerProduct BigOperators

theorem factor_actual_sorted_reference_with_arena {p:Parameters} {A base:CMatrix p.n} {k frozen:ℕ} {original ready flagState:MachineState}
    (obs:RoundObservation p A base k original ready flagState) (flag:flagState.indices 114016=2) (left:Bool)
    (s:MachineState) (pc:s.pc=0) (dimension:s.indices 0=p.n)
    (view:SourceView p.n (fun i:Fin p.n=>recordLevel p.L (weight ready i)) (physicalX p.n original) (physicalW p.n original)
      (physicalValues p.n original) frozen s):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let level:=orderedLevel levels
    let x:=fun i=>observedSource left (physicalX p.n original) (physicalW p.n original) (sortedPermutation levels i)
    ∃ (ticks:ℕ) (f:MachineState) (Q R:CMatrix p.n),execute (sortedFactorization left) ticks s=some f ∧ Halted (sortedFactorization left) f ∧
      ticks≤80000000*p.n^2*p.L ∧ QRPrefix le_rfl x (fun i=>2^(level i)) Q R ∧ UnitColumns Q ∧
      DenseFactors Q R f ∧ (∀ addr:ℕ,addr<s.indices 31 → f.memory addr=s.memory addr) ∧
      SourceView p.n levels (physicalX p.n original) (physicalW p.n original) (physicalValues p.n original) frozen f ∧
      f.indices 178100=p.n ∧ f.indices 178101=p.n ∧ s.indices 31≤f.indices 31 ∧ f.indices 31≤s.indices 31+100*(p.n+1)^3:=by
  intro levels level x
  let X:=physicalX p.n original
  let W:=physicalW p.n original
  let poles:=physicalValues p.n original
  let w:=fun i=>observedDual left X W (sortedPermutation levels i)
  let recorded:=RecordedSource levels X W poles frozen (s.indices 31) s.memory
  obtain ⟨t,g,init,hh,setup,initialArea,head⟩:=recorded_qr_start_with_arena levels X W poles s pc view dimension
  have stable:=recorded_source_stable levels X W poles view.live s.memory
  have beginQR:=qr_head_pc stable head 0
  have load:=actual_recorded_loader_with_arena (packed:=s.indices 31) (frozen:=frozen) left levels X W poles s.memory
  obtain ⟨bio,_,dual,normalized,_⟩:=observed_sorted_qr_columns obs flag left
  obtain ⟨mass,budget,read⟩:=sorted_rate_inputs obs flag
  have desc:Antitone level:=ordered_level_antitone levels
  let cost:=referenceLoadTime levels W
  obtain ⟨u,f,Q,R,run,done,price,cert,unit,finished,area⟩:=run_physical_qr_traversal_with_arena x w level desc bio dual normalized budget
    (columnProgram left) cost recorded stable load {g with pc:=0} rfl beginQR
  have charge:=quadratic_qr_price (by have:=p.order;omega:1≤p.n) p.level_positive level desc mass cost read
  let out:=relocateState initializePhysicalQR.length f
  have ff:QRTableFrame f out:=⟨le_rfl,fun _ _=>rfl,fun _ _ _ _ _=>rfl,fun _ _=>rfl⟩
  have stored:=dense_factors_transport finished.dense ff
  have preserved:recorded out:=stable _ _ finished.source le_rfl (fun _ _=>rfl) (fun _ _=>rfl)
  have finalArea:f.indices 31≤s.indices 31+100*(p.n+1)^3:=by
    change f.indices 31≤g.indices 31+_ at area;rw [initialArea] at area
    unfold denseSize at area;nlinarith only [area, Nat.zero_le p.n,Nat.zero_le (p.n^2),Nat.zero_le (p.n^3)]
  exact ⟨_,out,Q,R,execute_sequence _ _ s g f t u init hh run,halted_sequence _ _ _ done,by omega,
    cert,unit,stored,preserved.2,preserved.1,finished.dim,finished.rank,by have room:=finished.place.room;change s.indices 31≤f.indices 31;omega,finalArea⟩
end NLARootMixedQR
end
