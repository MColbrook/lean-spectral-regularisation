module

public import SpectralRegularisation.Implementation.RootSeedCoefficientAllocatedProgramWork
public import SpectralRegularisation.Implementation.RootSeedCoefficientAllocatedTransferWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientAllocatedMachine
open DeterministicSpectralRegularisation NLARootSeedStages
open scoped Matrix.Norms.L2Operator

theorem coefficientAllocatedProgram_correct
    (inverseProgram : Program) (q R : ℕ) (C : ℝ)
    (hSpec : NLAExternalUniformInverseBackend.StandaloneSpec inverseProgram q R 3 C)
    (hq : 2 ≤ q) (hC : 0 < C) (s : MachineState) (hpc : s.pc=0)
    (hn : 2 ≤ s.indices 0) (hDelta : 0 < s.registers 89) :
    ∃ (ticks : ℕ) (f : MachineState),
      execute (coefficientAllocatedProgram q R inverseProgram) ticks s=some f ∧
      Halted (coefficientAllocatedProgram q R inverseProgram) f ∧
      (ticks:ℝ) ≤ (2*C+1700)*((s.indices 0+1:ℕ):ℝ)^(3:ℕ) ∧ Output q R s f ∧
      ‖NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (f.indices 23) f.memory-
        NLARootSeedInitializedMachine.inputMatrix s‖ < s.registers 89/4 := by
  obtain ⟨t,mid,pairs,heMid,hhMid,htMid,hMid,hDistance⟩ :=
    NLARootSeedAllocatedMachine.allocatedProgram_correct
      inverseProgram q R C hSpec hC s hpc hn hDelta
  obtain ⟨hL,hTop,hK⟩ :=
    NLARootSeedCoefficientMatrixMachine.allocated_coefficient_inputs hMid hq hn
  have hCount := NLARootSeedCoefficientMatrixMachine.allocated_count hMid
  have hL0 : NLARootSeedCoefficientMatrixMachine.Layout q R {mid with pc:=0} :=
    ⟨hL.dimension,hL.polynomial_end,hL.krylov_end⟩
  obtain ⟨u,w,heW,hhW,htW,hW⟩ :=
    NLARootSeedCoefficientMatrixMachine.coefficientMatrixProgram_correct
      inverseProgram q R C hSpec hq hC {mid with pc:=0} rfl hL0 hTop hK
  have hNil : StageRuns [] {w with pc:=0} 0 {w with pc:=0} := ⟨rfl,rfl,rfl⟩
  have h2 := prepend_runs heW hhW hNil
  have h1 := prepend_runs heMid hhMid h2
  let f := shiftedFinal (sources q R inverseProgram) {w with pc:=0}
  have hRuns : StageRuns (sources q R inverseProgram) s (t+1+u+1) f := by
    simpa only [sources,f,shiftedFinal,List.foldr_cons,List.foldr_nil,
      Nat.add_assoc,Nat.add_zero] using h1
  have hEnd := shiftedFinal_fields (sources q R inverseProgram) {w with pc:=0}
  have hFinal : NLARootSeedCoefficientMatrixMachine.Output q R {mid with pc:=0} f :=
    hW.fields_transfer hEnd.1 hEnd.2.1 hEnd.2.2
  have hOutput : Output q R s f := by
    constructor
    · exact ⟨mid,pairs,hMid,hFinal⟩
    · exact hFinal.count.trans hCount
    · intro i hi
      exact (hFinal.data.foreign.indices i hi).trans (hMid.indices i (by omega))
    · intro r hr
      exact (hFinal.data.foreign.reals r (by omega)).trans (hMid.reals r hr)
  have htW' : (u:ℝ) ≤ (C+500)*((s.indices 0+1:ℕ):ℝ)^(3:ℕ) := by
    simpa only [hCount] using htW
  refine ⟨t+1+u+1,f,stages_execute hRuns,stages_halted hRuns,
    coefficientAllocated_clock_bound _ t u C htMid htW',hOutput,?_⟩
  have hB := hFinal.matrix_preserved (s.indices 0) (mid.indices 23)
    (NLARootSeedCoefficientMatrixMachine.allocated_bbase_before_reverse hMid hn)
  rw [hFinal.bbase,hB]
  exact hDistance

theorem exists_coefficientAllocated_program :
    ∃ (q R : ℕ) (C : ℝ) (code : Program), 2 ≤ q ∧ q*q ≤ R ∧ 0 < C ∧
      ∀ s : MachineState, s.pc=0 → 2 ≤ s.indices 0 → 0 < s.registers 89 →
        ∃ (ticks : ℕ) (f : MachineState),
          execute code ticks s=some f ∧ Halted code f ∧
          (ticks:ℝ) ≤ C*((s.indices 0+1:ℕ):ℝ)^(3:ℕ) ∧ Output q R s f ∧
          ‖NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (f.indices 23) f.memory-
            NLARootSeedInitializedMachine.inputMatrix s‖ < s.registers 89/4 := by
  obtain ⟨q,R,C,p,hq,hR,hC,hStandalone,hCaller⟩ :=
    NLARootCubicInverseClient.exists_fixed_inverse_program_cubic
  refine ⟨q,R,2*C+1700,coefficientAllocatedProgram q R p,hq,hR,by linarith,?_⟩
  intro s hp hn hDelta
  exact coefficientAllocatedProgram_correct p q R C hStandalone hq hC s hp hn hDelta

end NLARootSeedCoefficientAllocatedMachine
end
