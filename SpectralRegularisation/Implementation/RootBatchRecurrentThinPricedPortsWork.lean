module

public import SpectralRegularisation.Implementation.RootBatchRecurrentThinSetupPortsWork
public import SpectralRegularisation.Implementation.RootBatchRecurrentThinEnvelopeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.PrecisionGroups
  NLARootBatch.OccupiedGroups NLARootBatch.GroupDriver NLARootBatch.ReferencePrecision NLARootLocalStagePotential
  NLARootIndividualReference NLAIndividualReferenceSelector NLAResolventTrueVectors

/-- Charge the actual two-sided reconstruction at the current low rank,
retaining its computed tables and the physical ports used by the next rank. -/
theorem priced_recurrent_thin_both_ports {p : Parameters} {r l F G j k : ℕ} {A base : CMatrix p.n}
    {checkpoint ready selected : MachineState} (obs : RoundObservation p A base j checkpoint ready selected)
    (flag : selected.indices 114016=2) (D : SourceData p.n r l) (matchW : D.W₀=physicalW p.n checkpoint)
    (widthR : numeratorWidth false r l≤k+1) (widthL : numeratorWidth true r l≤k+1)
    (s : MachineState) (pc : s.pc=0) :
    let levels:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel levels
    let N:=groupCount lev
    let original:=s.indices 180013
    let R:=s.indices 183040
    let L:=s.indices 183041
    let high:=s.indices 183049
    s.indices 178100=p.n → s.indices 180012=N →
    F≤R → G≤R → original+5*N≤R → R+21*N≤L → L+21*N≤high → high≤s.indices 31 →
    SourceView p.n levels D.X₀ D.W₀ D.eigenvals F s → NumeratorInputs D G s →
    (∀ z,StoredRun lev original z s.memory) →
    ∃ (u v : ℕ) (mid f : MachineState),
      execute (thinSweepProgram false) u s=some mid ∧ Halted (thinSweepProgram false) mid ∧
      execute bothThinSweeps (u+1+v) s=some f ∧ Halted bothThinSweeps f ∧
      u+1+v≤8000013*p.n*(p.L+1)*(k+2)^2 ∧
      s.indices 31≤f.indices 31 ∧ (∀ i∈staticSweepPorts,f.indices i=s.indices i) ∧
      (∀ left (g : Fin N),OriginalReadableThin left D levels ((if left then L else R)+21*g.val)
        (runStart lev g) (groupSize lev g) (2^groupLevel lev g) high (f.indices 31) f.memory) ∧
      (∀ x,x<s.indices 31 → (∀ (left : Bool) (g : Fin N) i,isThinOffset i → x≠(if left then L else R)+21*g.val+i) →
        f.memory x=s.memory x) := by
  intro levels lev N original R L high dim count FS GS dir order area fresh view raw groups
  obtain ⟨u,v,mid,f,first,hfirst,ex,hf,priceR,priceL,grow,ports,data,mem⟩:=
    recurrent_thin_both_ports obs flag D matchW s pc dim count FS GS dir order area fresh view raw groups
  have boundR:=observed_recurrent_thin_envelope obs flag D matchW false widthR
  have boundL:=observed_recurrent_thin_envelope obs flag D matchW true widthL
  have countBound:N≤p.n:=count_le_dimension lev
  have n1:1≤p.n:=by have:=p.order;omega
  have unit:1≤p.n*(p.L+1)*(k+2)^2:=Nat.succ_le_of_lt (by positivity)
  have dimBound:p.n≤p.n*(p.L+1)*(k+2)^2:=by
    have positive:1≤(p.L+1)*(k+2)^2:=Nat.succ_le_of_lt (by positivity)
    nlinarith only [positive]
  refine ⟨u,v,mid,f,first,hfirst,ex,hf,?_,grow,ports,data,mem⟩
  nlinarith only [priceR,priceL,boundR,boundL,countBound,unit,dimBound]
#print axioms priced_recurrent_thin_both_ports
end NLARootBatch.ReferenceTransport
end
