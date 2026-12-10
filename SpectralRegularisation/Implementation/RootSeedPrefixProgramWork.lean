module

public import SpectralRegularisation.Implementation.RootSeedTargetRowExecutionWork
public import SpectralRegularisation.Implementation.SeedEigenvectorGramBridgeWork
public import SpectralRegularisation.Implementation.RootSeedTriangularCertificateWork
public import SpectralRegularisation.Implementation.SeedTriangularJitterAllocatedGeometryWork
public import SpectralRegularisation.Implementation.RootSeedEigenvectorProductWork

@[expose] public section

/-! One fixed seed-prefix chain. The coefficient program and its fixed
scheme are chosen once before all matrix, dimension and tolerance inputs.
The later four programs are the already checked actual implementations. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrefixProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARootSeedRowUpdateMachine

def sources (coefficientProgram : Program) : List Program := [coefficientProgram,
  NLARootSeedTargetRowProgram.targetRowProgram,NLASeedEigenvectorDirectProgram.eigenvectorProgram,
  NLARootSeedTriangularProgram.triangularProgram,NLASeedTriangularJitterAllocatedProgram.triangularJitterProgram]

def size (coefficientProgram : Program) : ℕ := ((sources coefficientProgram).map List.length).sum
def seedPrefixProgram (coefficientProgram : Program) : Program :=
  chainCode (sources coefficientProgram) 0 (size coefficientProgram) ++ [.halt]

def coefficientFrontier (q R : ℕ) (initial : MachineState) : ℕ :=
  NLARootSeedCoefficientMatrixMachine.workspaceEnd q R
    {run NLARootSeedAllocatedMachine.allocatorAssignments initial with pc:=0}

def budgetInput (q R : ℕ) (initial : MachineState) : MachineState :=
  {initial with indices:=Function.update initial.indices 31 (coefficientFrontier q R initial)}

def timeBudget (q R : ℕ) (C : ℝ) (initial : MachineState) : ℝ :=
  C*((initial.indices 0+1:ℕ):ℝ)^3+
    NLARootSeedTargetRowProgram.timeBudget (budgetInput q R initial)+
    ((1200*(initial.indices 0+1)^3+200*(initial.indices 0+1)^2+5:ℕ):ℝ)

def CoefficientSpec (q R : ℕ) (C : ℝ) (code : Program) : Prop :=
  ∀ initial : MachineState,initial.pc=0 → 2 ≤ initial.indices 0 → 0 < initial.registers 89 →
    ∃ ticks final,execute code ticks initial=some final ∧ Halted code final ∧
      (ticks:ℝ) ≤ C*((initial.indices 0+1:ℕ):ℝ)^3 ∧
      NLARootSeedCoefficientAllocatedMachine.Output q R initial final ∧ CoefficientData final

theorem compiled_length (code : Program) :
    (chainCode (sources code) 0 (size code)).length=size code := chainCode_length _ _ _

theorem prefix_halted (code : Program) (s : MachineState) (hp : s.pc=size code) :
    Halted (seedPrefixProgram code) s := by
  have h := instruction_at_prefix (chainCode (sources code) 0 (size code)) [] .halt
  rw [compiled_length] at h
  simpa only [Halted,seedPrefixProgram,hp] using h

theorem chain_executes (code : Program) {initial final : MachineState} {ticks : ℕ}
    (h : ChainExecution (sources code) initial ticks final) (hp : initial.pc=0) :
    execute (seedPrefixProgram code) ticks initial=some {final with pc:=size code} := by
  exact NLARootChargedChainEndpoint.chain_executes (sources code) (size code)
    (by simp [sources]) initial final ticks hp h

theorem exists_coefficient_spec : ∃ q R C code,2 ≤ q ∧ q*q ≤ R ∧ 0 < C ∧ CoefficientSpec q R C code := by
  obtain ⟨q,R,C,code,hq,hR,hC,hCode⟩ := exists_coefficient_data_program
  refine ⟨q,R,C,code,hq,hR,hC,?_⟩
  intro initial hp hn hd
  obtain ⟨ticks,final,he,hh,hClock,hOutput,hData,_⟩ := hCode initial hp hn hd
  exact ⟨ticks,final,he,hh,hClock,hOutput,hData⟩

end NLARootSeedPrefixProgram
end
