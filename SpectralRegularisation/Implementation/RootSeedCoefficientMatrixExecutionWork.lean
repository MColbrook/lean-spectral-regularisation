module

public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixUpperWork
public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixProductWork
public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixInverseWork
public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixOutputWork
public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixClockWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientMatrixMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

theorem coefficientMatrix_runs (inverseProgram : Program) (q R : ℕ) (C : ℝ)
    (hSpec : NLAExternalUniformInverseBackend.StandaloneSpec inverseProgram q R 3 C)
    (hq : 2 ≤ q) (hC : 0 < C) (initial : MachineState) (hp : initial.pc=0)
    (hL : Layout q R initial)
    (hTop : NLAPolynomialDegree.readComplex initial.memory (initial.indices 26) (initial.indices 0)=1)
    (hK : IsUnit (NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0)
      (initial.indices 19) initial.memory)) :
    ∃ ticks f, StageRuns (sources q R inverseProgram) initial ticks f ∧
      (ticks:ℝ) ≤ (C+500)*((initial.indices 0+1:ℕ):ℝ)^(3:ℕ) ∧ Output q R initial f := by
  let c := run (captureAssignments q R) initial
  obtain ⟨heC,hhC,hpcC⟩ := program_correct (captureAssignments q R) initial hp
  have hc : Cache q R initial c := capture_cache q R initial
  let a := run capacityAssignments {c with pc:=0}
  obtain ⟨heA,hhA,hpcA⟩ := program_correct capacityAssignments {c with pc:=0} rfl
  have ha : Allocated q R initial a := capacity_values (hc.pc_transfer 0)
  have hMemA : a.memory=initial.memory :=
    (run_memory capacityAssignments {c with pc:=0}).trans (run_memory (captureAssignments q R) initial)
  have hFA : ForeignFrame initial a :=
    ((setters_foreign q R (captureAssignments q R) (by simp) initial).pc_transfer 0).trans
      (setters_foreign q R capacityAssignments (by simp) {c with pc:=0})
  let b := run upperAssignments {a with pc:=0}
  obtain ⟨heB,hhB,hpcB⟩ := program_correct upperAssignments {a with pc:=0} rfl
  obtain ⟨tu,u,heU,hhU,htU,hU⟩ := upper_phase q R initial a hL ha hMemA hFA hTop
  let p := run productAssignments {u with pc:=0}
  obtain ⟨heP,hhP,hpcP⟩ := program_correct productAssignments {u with pc:=0} rfl
  obtain ⟨v,heV,hhV,hV⟩ := product_phase q R initial u hL hU hK
  let i := run inverseAssignments {v with pc:=0}
  obtain ⟨heI,hhI,hpcI⟩ := program_correct inverseAssignments {v with pc:=0} rfl
  obtain ⟨ti,w,heW,hhW,htW,hW⟩ := inverse_phase inverseProgram q R C hSpec hq initial v hL hV
  let o := run restoreAssignments {w with pc:=0}
  obtain ⟨heO,hhO,hpcO⟩ := program_correct restoreAssignments {w with pc:=0} rfl
  have hNil : StageRuns [] {o with pc:=0} 0 {o with pc:=0} := ⟨rfl,rfl,rfl⟩
  have h9 := prepend_runs heO hhO hNil
  have h8 := prepend_runs heW hhW h9
  have h7 := prepend_runs heI hhI h8
  have h6 := prepend_runs heV hhV h7
  have h5 := prepend_runs heP hhP h6
  have h4 := prepend_runs heU hhU h5
  have h3 := prepend_runs heB hhB h4
  have h2 := prepend_runs heA hhA h3
  have h1 := prepend_runs heC hhC h2
  let ticks := 17+1+17+1+4+1+tu+1+5+1+
    NLAOrdinaryRectangularProductProgram.clock (initial.indices 0) (initial.indices 0)+1+
    3+1+ti+1+18+1
  let f := shiftedFinal (sources q R inverseProgram) {o with pc:=0}
  have hRuns : StageRuns (sources q R inverseProgram) initial ticks f := by
    convert h1 using 1 <;>
      dsimp [sources,captureProgram,capacityProgram,upperSetupProgram,productSetupProgram,
        inverseSetupProgram,restoreProgram,ticks,f,shiftedFinal,captureAssignments,
        capacityAssignments,upperAssignments,productAssignments,inverseAssignments,restoreAssignments] <;> ring
  have hEnd := shiftedFinal_fields (sources q R inverseProgram) {o with pc:=0}
  have hMem : f.memory=w.memory := hEnd.1.trans (run_memory restoreAssignments {w with pc:=0})
  have hAllocated : Allocated q R initial f := by
    apply (setters_allocated (hW.allocated.pc_transfer 0) restoreAssignments (by simp)).preserved
    intro j hi hj
    exact congrFun hEnd.2.2 j
  have hForeign : ForeignFrame w f := by
    constructor
    · intro j hj
      exact (congrFun hEnd.2.2 j).trans
        (setters_high q R restoreAssignments (by simp) {w with pc:=0} j hj)
    · intro j hj
      exact (congrFun hEnd.2.1 j).trans (congrFun (run_reals restoreAssignments {w with pc:=0}) j)
  have hOutput : Output q R initial f :=
    ⟨(restored_values (hW.allocated.pc_transfer 0)).indices_transfer hEnd.2.2,
     hW.transfer hAllocated hMem hForeign⟩
  exact ⟨ticks,f,hRuns,coefficientMatrix_clock_bound _ tu ti C hC htU htW,hOutput⟩

theorem coefficientMatrixProgram_correct (inverseProgram : Program) (q R : ℕ) (C : ℝ)
    (hSpec : NLAExternalUniformInverseBackend.StandaloneSpec inverseProgram q R 3 C)
    (hq : 2 ≤ q) (hC : 0 < C) (initial : MachineState) (hp : initial.pc=0)
    (hL : Layout q R initial)
    (hTop : NLAPolynomialDegree.readComplex initial.memory (initial.indices 26) (initial.indices 0)=1)
    (hK : IsUnit (NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0)
      (initial.indices 19) initial.memory)) :
    ∃ ticks f, execute (coefficientMatrixProgram q R inverseProgram) ticks initial=some f ∧
      Halted (coefficientMatrixProgram q R inverseProgram) f ∧
      (ticks:ℝ) ≤ (C+500)*((initial.indices 0+1:ℕ):ℝ)^(3:ℕ) ∧ Output q R initial f := by
  obtain ⟨ticks,f,hr,ht,ho⟩ := coefficientMatrix_runs inverseProgram q R C hSpec hq hC initial hp hL hTop hK
  exact ⟨ticks,f,stages_execute hr,stages_halted hr,ht,ho⟩

theorem exists_coefficientMatrix_program :
    ∃ (q R : ℕ) (C : ℝ) (code : Program), 2 ≤ q ∧ q*q ≤ R ∧ 0 < C ∧
      ∀ initial : MachineState, initial.pc=0 → Layout q R initial →
        NLAPolynomialDegree.readComplex initial.memory (initial.indices 26) (initial.indices 0)=1 →
        IsUnit (NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0)
          (initial.indices 19) initial.memory) →
        ∃ ticks f, execute code ticks initial=some f ∧ Halted code f ∧
          (ticks:ℝ) ≤ C*((initial.indices 0+1:ℕ):ℝ)^(3:ℕ) ∧ Output q R initial f := by
  obtain ⟨q,R,C,p,hq,hR,hC,hStandalone,hCaller⟩ :=
    NLARootCubicInverseClient.exists_fixed_inverse_program_cubic
  refine ⟨q,R,C+500,coefficientMatrixProgram q R p,hq,hR,by linarith,?_⟩
  intro initial hp hL hTop hK
  exact coefficientMatrixProgram_correct p q R C hStandalone hq hC initial hp hL hTop hK

end NLARootSeedCoefficientMatrixMachine
end
