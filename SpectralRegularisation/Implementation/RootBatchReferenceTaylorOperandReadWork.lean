module

public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalTaylorRatiosWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- The structured numerator factor has k columns in its actual low U
array. The contraction has n target columns in its k-by-n H_A*c array. -/
def sourceTaylorAddresses:List Assignment:=[.literal 190455 2,.mul 190456 190452 190455,.add 190456 181231 190456,
  .mul 190457 190452 132853,.add 190457 190457 190451,.mul 190457 190457 190455,.add 190457 132854 190457]
def targetTaylorAddresses:List Assignment:=[.literal 190455 2,.mul 190456 190453 190455,.add 190456 190450 190456,
  .mul 190457 190451 180000,.add 190457 190457 190453,.mul 190457 190457 190455,.add 190457 184205 190457]
def readTaylorPair:Program:=[.indexLiteral 190458 1 1,.read 190410 190456 2,.indexAdd 190456 190456 190458 3,
  .read 190411 190456 4,.read 190401 190457 5,.indexAdd 190457 190457 190458 6,.read 190402 190457 7,.halt]
def loadedTaylorPair (s:MachineState):MachineState:=
  let a:=s.indices 190456
  let c:=s.indices 190457
  let ix:=Function.update (Function.update (Function.update s.indices 190458 1) 190456 (a+1)) 190457 (c+1)
  let rg:=Function.update (Function.update s.registers 190410 (s.memory a)) 190411 (s.memory (a+1))
  {s with pc:=7,indices:=ix,registers:=Function.update (Function.update rg 190401 (s.memory c)) 190402 (s.memory (c+1))}
theorem read_taylor_pair (s:MachineState) (pc:s.pc=0):
    ∃ f,execute readTaylorPair 7 s=some f ∧ Halted readTaylorPair f ∧
      pointAt f=NLAPolynomialDegree.readComplex s.memory (s.indices 190456) 0 ∧
      termAt f=NLAPolynomialDegree.readComplex s.memory (s.indices 190457) 0 ∧ f.memory=s.memory ∧
      (∀ k,k∉[190456,190457,190458] → f.indices k=s.indices k) ∧
      ∀ k,k∉[190401,190402,190410,190411] → f.registers k=s.registers k:=by
  refine ⟨loadedTaylorPair s,?_,rfl,?_,?_,rfl,?_,?_⟩
  · simp [execute,step,readTaylorPair,loadedTaylorPair,pc,Function.update_apply]
  · apply Complex.ext <;> simp [pointAt,loadedTaylorPair,NLAPolynomialDegree.readComplex]
  · apply Complex.ext <;> simp [termAt,loadedTaylorPair,NLAPolynomialDegree.readComplex]
  · intro k h;simp at h;simp [loadedTaylorPair,Function.update_apply,h]
  · intro k h;simp at h;simp [loadedTaylorPair,Function.update_apply,h]

theorem source_taylor_addresses (s:MachineState):
    let f:=run sourceTaylorAddresses s
    f.indices 190456=s.indices 181231+2*s.indices 190452 ∧
      f.indices 190457=s.indices 132854+2*(s.indices 190452*s.indices 132853+s.indices 190451) ∧
      f.memory=s.memory ∧ f.registers=s.registers ∧ ∀ k,k∉[190455,190456,190457] → f.indices k=s.indices k:=by
  intro f;refine ⟨?_,?_,run_memory _ _,run_reals _ _,?_⟩
  · simp [f,sourceTaylorAddresses,run,destination,applyAssignment,value,Nat.mul_comm]
  · simp [f,sourceTaylorAddresses,run,destination,applyAssignment,value,Nat.mul_comm]
  · intro k good;simp at good;simp [f,sourceTaylorAddresses,run,applyAssignment,destination,value,Function.update_apply,good]

theorem target_taylor_addresses (s:MachineState):
    let f:=run targetTaylorAddresses s
    f.indices 190456=s.indices 190450+2*s.indices 190453 ∧
      f.indices 190457=s.indices 184205+2*(s.indices 190451*s.indices 180000+s.indices 190453) ∧
      f.memory=s.memory ∧ f.registers=s.registers ∧ ∀ k,k∉[190455,190456,190457] → f.indices k=s.indices k:=by
  intro f;refine ⟨?_,?_,run_memory _ _,run_reals _ _,?_⟩
  · simp [f,targetTaylorAddresses,run,destination,applyAssignment,value,Nat.mul_comm]
  · simp [f,targetTaylorAddresses,run,destination,applyAssignment,value,Nat.mul_comm]
  · intro k good;simp at good;simp [f,targetTaylorAddresses,run,applyAssignment,destination,value,Function.update_apply,good]
end NLARootBatch.MomentGeometry
end
