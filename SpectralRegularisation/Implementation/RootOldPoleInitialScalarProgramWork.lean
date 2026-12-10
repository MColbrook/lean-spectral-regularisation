module

public import SpectralRegularisation.Implementation.RootOldPoleScaleExecutionWork
public import SpectralRegularisation.Implementation.RootOldPoleEtaMinimumWork
public import SpectralRegularisation.Implementation.RootOldPoleParameterSigmaWork

@[expose] public section

/-! Fixed scalar prelude for the source-first approved old-pole runtime.
The existing scale/eta/parameter/power/minimum proofs are attributed reuse.
The precise parameter and sigma frames retain REAL106175 eta and106180 r. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleInitialScalar
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement

def sources : List Program := [NLARootOldPoleScaleExecution.scaleProgram,
  NLARootOldPoleEtaMinimum.etaMinimumProgram,
  NLARootOldPoleParameterExecution.parameterProgram,
  NLARootOldPoleSigmaProgram.sigmaProgram]

def size : ℕ := (sources.map List.length).sum

def scalarProgram : Program := chainCode sources 0 size++[.halt]

structure Values (initial final : MachineState) : Prop where
  incoming_radius : final.registers 106180=initial.registers 106180
  alpha : final.registers 106102=NLARootOldPoleFrobenius.fieldScale
    (readMatrix initial.memory (initial.indices 91088) (initial.indices 0))
  beta : final.registers 106103=NLARootOldPoleFrobenius.fieldScale
    (readMatrix initial.memory (initial.indices 91089) (initial.indices 0))
  eta : final.registers 106175=NLARootOldPoleEtaMinimum.eta initial
  radius : final.registers 106120=min (initial.registers 106180) (final.registers 106175)
  radius_positive : 0 < final.registers 106120
  radius_le_input : final.registers 106120 ≤ initial.registers 106180
  radius_le_eta : final.registers 106120 ≤ final.registers 106175
  lower_bound : final.registers 106121=NLARootOldPoleParameterExecution.paperG0 initial
  circle_power : final.registers 106122=(8:ℝ)^(initial.indices 0*(initial.indices 0-1))
  sigma : final.registers 106134=NLARootOldPoleDiscriminant.starterScale
    (initial.indices 0) (final.registers 106120) (final.registers 106121)

structure Result (initial final : MachineState) : Prop where
  values : Values initial final
  dimension : final.indices 0=initial.indices 0
  memory : final.memory=initial.memory
  indices : ∀ i,5 ≤ i → (i < 59000 ∨ 59106 ≤ i) → (i < 106000 ∨ 107000 ≤ i) →
    final.indices i=initial.indices i
  reals : ∀ i,79 ≤ i → (i < 106000 ∨ 107000 ≤ i) → final.registers i=initial.registers i

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted scalarProgram s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,scalarProgram,hp,size] using h

theorem chain_executes {initial final : MachineState} {ticks : ℕ}
    (h : ChainExecution sources initial ticks final) (hp : initial.pc=0) :
    execute scalarProgram ticks initial=some {final with pc:=size} := by
  exact NLARootChargedChainEndpoint.chain_executes sources size
    (by change (_::_)≠[];intro h;cases h) initial final ticks hp h

theorem Values.transfer {initial current final : MachineState} (h : Values initial current)
    (hf : ∀ i,i∈[106180,106102,106103,106175,106120,106121,106122,106134] →
      final.registers i=current.registers i) : Values initial final := by
  have hR:=hf 106180 (by simp)
  have hA:=hf 106102 (by simp)
  have hB:=hf 106103 (by simp)
  have hE:=hf 106175 (by simp)
  have hH:=hf 106120 (by simp)
  have hG:=hf 106121 (by simp)
  have hP:=hf 106122 (by simp)
  have hS:=hf 106134 (by simp)
  exact ⟨hR.trans h.incoming_radius,hA.trans h.alpha,hB.trans h.beta,
    hE.trans h.eta,by rw [hH,hE];exact h.radius,by rw [hH];exact h.radius_positive,
    by rw [hH];exact h.radius_le_input,by rw [hH,hE];exact h.radius_le_eta,
    hG.trans h.lower_bound,hP.trans h.circle_power,by rw [hS,hH,hG];exact h.sigma⟩

theorem Values.pc_transfer {initial final : MachineState} (h : Values initial final) (pc : ℕ) :
    Values initial {final with pc:=pc} := by exact {h with}

theorem result_pc_transfer {initial final : MachineState} (h : Result initial final) (pc : ℕ) :
    Result initial {final with pc:=pc} := by exact {h with values:=h.values.pc_transfer pc}

end NLARootOldPoleInitialScalar
end
