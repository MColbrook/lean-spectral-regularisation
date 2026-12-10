module

public import SpectralRegularisation.Implementation.RootSeedAllocatedOutputWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedAllocatedMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages
open scoped Matrix.Norms.L2Operator

theorem allocatedProgram_correct (inverseProgram : Program) (q R : ℕ) (C : ℝ)
    (hSpec : NLAExternalUniformInverseBackend.StandaloneSpec inverseProgram q R 3 C)
    (hC : 0 < C) (s : MachineState) (hpc : s.pc=0)
    (hn : 2 ≤ s.indices 0) (hDelta : 0 < s.registers 89) :
    ∃(ticks : ℕ) (f : MachineState)
      (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))),
      execute (allocatedProgram inverseProgram) ticks s=some f ∧ Halted (allocatedProgram inverseProgram) f ∧
      (ticks:ℝ) ≤ (C+1100)*((s.indices 0+1:ℕ):ℝ)^(3:ℕ) ∧ Output q R s f pairs ∧
      ‖NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (f.indices 23) f.memory-
        NLARootSeedInitializedMachine.inputMatrix s‖ < s.registers 89/4 :=by
  let a:=run allocatorAssignments s
  obtain ⟨heA,hhA⟩:=allocator_execute s hpc
  have hDelta' : 0 < ({a with pc:=0}:MachineState).registers 89 :=by
    change 0 < (run allocatorAssignments s).registers 89
    rw [run_reals]
    exact hDelta
  obtain ⟨t,k,pairs,heK,hhK,htK,hK,hDistance⟩:=
    NLARootSeedCharacteristicMachine.characteristicProgram_correct inverseProgram q R C hSpec hC
      {a with pc:=0} rfl (allocator_layout s hn) hDelta'
  have hNil : StageRuns [] {k with pc:=0} 0 {k with pc:=0}:=⟨rfl,rfl,rfl⟩
  have h2:=prepend_runs heK hhK hNil
  have h1:=prepend_runs heA hhA h2
  let f:=shiftedFinal (sources inverseProgram) {k with pc:=0}
  have hRuns : StageRuns (sources inverseProgram) s (13+1+t+1) f :=by
    simpa only [sources,f,shiftedFinal,List.foldr_cons,List.foldr_nil,Nat.add_assoc,Nat.add_zero] using h1
  have hEnd:=shiftedFinal_fields (sources inverseProgram) {k with pc:=0}
  have ho : Output q R s f pairs :=by
    constructor
    · exact characteristic_output_transfer hK hEnd.1 hEnd.2.1 hEnd.2.2
    · intro i hi
      exact (congrFun hEnd.2.2 i).trans
        ((hK.indices i (by omega)).trans (allocator_high s i hi))
    · intro r hr
      exact (congrFun hEnd.2.1 r).trans
        ((hK.reals r hr).trans (congrFun (run_reals allocatorAssignments s) r))
  have hB : f.indices 23=a.indices 23:=(congrFun hEnd.2.2 23).trans hK.seed.bbase
  have htK' : (t:ℝ) ≤ (C+1000)*((s.indices 0+1:ℕ):ℝ)^(3:ℕ) :=by
    simpa only [a,(allocator_values s).1] using htK
  refine ⟨13+1+t+1,f,pairs,stages_execute hRuns,stages_halted hRuns,
    allocated_clock_bound _ t C htK',ho,?_⟩
  rw [hB,hEnd.1]
  have hReduced :
      ‖NLARootSeedKrylovWordBridge.matrixWords ((run allocatorAssignments s).indices 0)
          (a.indices 23) k.memory-
        NLARootSeedKrylovWordBridge.matrixWords ((run allocatorAssignments s).indices 0)
          (s.indices 15) s.memory‖ < s.registers 89/4 :=by
    simpa only [a,NLARootSeedInitializedMachine.inputMatrix,run_memory,run_reals,
      (allocator_values s).2.1] using hDistance
  have hNorm:=NLARootSeedCharacteristicMachine.decoded_difference_norm_congr
    ((run allocatorAssignments s).indices 0) (s.indices 0)
    (a.indices 23) (s.indices 15) k.memory s.memory (allocator_values s).1
  rw [hNorm] at hReduced
  exact hReduced

theorem exists_allocated_program :
    ∃(q R : ℕ) (C : ℝ) (program : Program), 2 ≤ q ∧ q*q ≤ R ∧ 0 < C ∧
      ∀(s : MachineState), s.pc=0 → 2 ≤ s.indices 0 → 0 < s.registers 89 →
      ∃(ticks : ℕ) (f : MachineState)
        (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))),
        execute program ticks s=some f ∧ Halted program f ∧
        (ticks:ℝ) ≤ C*((s.indices 0+1:ℕ):ℝ)^(3:ℕ) ∧ Output q R s f pairs ∧
        ‖NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (f.indices 23) f.memory-
          NLARootSeedInitializedMachine.inputMatrix s‖ < s.registers 89/4 :=by
  obtain ⟨q,R,C,p,hq,hR,hC,hStandalone,hCaller⟩:=
    NLARootCubicInverseClient.exists_fixed_inverse_program_cubic
  refine ⟨q,R,C+1100,allocatedProgram p,hq,hR,by linarith,?_⟩
  intro s hpc hn hDelta
  exact allocatedProgram_correct p q R C hStandalone hC s hpc hn hDelta

end NLARootSeedAllocatedMachine
end
