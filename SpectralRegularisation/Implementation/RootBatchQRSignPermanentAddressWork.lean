module

public import SpectralRegularisation.Implementation.RootBatchQRSignOrientationBankWordsWork
public import SpectralRegularisation.Implementation.RootBatchGeneralSignBankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def signAddressArgs : List Assignment:=[
  .literal 179070 10,.literal 179071 3,.literal 179072 2,
  .mul 179073 177004 179070,.add 179073 179073 179071,
  .mul 179074 177004 177003,.mul 179074 179074 179072,
  .add 179075 179073 179074,.add 179063 177002 179075,.add 179062 179063 177003,
  .add 130805 179062 177003,.add 130805 130805 179074,.add 130806 130805 177003,
  .add 179076 130806 177003,.add 31 31 179076]
def signAddresses:=program signAddressArgs
def signAddressed (a : MachineState):=run signAddressArgs a
theorem sign_addresses (a : MachineState) (pc : a.pc=0) (m n : ℕ) (md : a.indices 177004=m) (nd : a.indices 177003=n) :
    let f:=signAddressed a
    let base:=a.indices 177002
    execute signAddresses 15 a=some f ∧ Halted signAddresses f ∧ f.indices 179062=rawBase m n base false ∧
      f.indices 179063=rawBase m n base true ∧ f.indices 130805=nomBase m n base false ∧ f.indices 130806=nomBase m n base true ∧
      f.indices 31=a.indices 31+nomBase m n base true+n ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀ k,k<179062 ∨ 179076<k → k≠31 → k≠130805 → k≠130806 → f.indices k=a.indices k:=by
  intro f base;obtain ⟨go,hh,_⟩:=NLANaturalIndexCode.program_correct signAddressArgs a pc
  refine ⟨go,hh,?_,?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals try (simp [f,base,signAddressed,signAddressArgs,run,applyAssignment,value,destination,rawBase,nomBase,outerSignBase,outerCoefficientBase,
      twoPassLeftBase,twoPassRightBase,scaledOutputBase,md,nd];ring)
  intro k outside n31 nu nv
  have away : ∀ j,j∈[179062,179063,179070,179071,179072,179073,179074,179075,179076] → k≠j:=by intro j hj;simp at hj;omega
  simp [f,signAddressed,signAddressArgs,run,applyAssignment,destination,Function.update_of_ne n31,Function.update_of_ne nu,
    Function.update_of_ne nv,Function.update_of_ne (away 179062 (by decide)),Function.update_of_ne (away 179063 (by decide)),
    Function.update_of_ne (away 179070 (by decide)),Function.update_of_ne (away 179071 (by decide)),Function.update_of_ne (away 179072 (by decide)),
    Function.update_of_ne (away 179073 (by decide)),Function.update_of_ne (away 179074 (by decide)),Function.update_of_ne (away 179075 (by decide)),
    Function.update_of_ne (away 179076 (by decide))]
end NLARootBatch.Packed
end
