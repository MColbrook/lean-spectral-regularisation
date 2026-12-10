module

public import SpectralRegularisation.Implementation.StructuredInverseDFSLayoutDefinitionsWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSLayoutProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLAStructuredInverseDFSLayout

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem layout_trace (N n w base : ℕ) (s : MachineState)
    (hN : s.indices 6000 = N) (hn : s.indices 6002 = n) (hw : s.indices 6004 = w)
    (hBase : s.indices 6003 = base) (hZero : s.indices 6010 = 0) (hTwo : s.indices 6012 = 2) :
    ∃ final, ChainExecution [program layoutArguments] s 38 final ∧ CacheValues N n w base final ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ i, 6000 ≤ i → i ≤ 6012 → final.indices i = s.indices i) ∧
      (∀ i, 6100 ≤ i → final.indices i = s.indices i) := by
  generalize hFinal : run layoutArguments {s with pc := 0} = final
  have he := NLASkinnyDenseSetup.assignment_trace layoutArguments s
  rw [hFinal] at he
  have hi (i : ℕ) (hout : i < 6020 ∨ 6064 ≤ i) : final.indices i = s.indices i := by
    rw [←hFinal]
    apply run_index_outside
    simp [layoutArguments,destination]
    omega
  have hN' := (hi 6000 (by omega)).trans hN
  have hn' := (hi 6002 (by omega)).trans hn
  have hw' := (hi 6004 (by omega)).trans hw
  have hBase' := (hi 6003 (by omega)).trans hBase
  have hZero' := (hi 6010 (by omega)).trans hZero
  have hTwo' := (hi 6012 (by omega)).trans hTwo
  have hSafe : NLANaturalIndexSSA.Safe layoutArguments := by decide
  have hEquations := NLANaturalIndexSSA.run_equations layoutArguments hSafe {s with pc := 0}
  rw [hFinal] at hEquations
  simp only [layoutArguments,List.forall_mem_cons,List.forall_mem_nil,and_true,value,destination] at hEquations
  rcases hEquations with ⟨h6060,h6020,h6061,h6021,h6062,h6022,h6063,h6023,h6024,h6025,
    h6026,h6027,h6028,h6029,h6030,h6031,h6032,h6033,h6034,h6035,h6036,h6037,h6038,h6039,
    h6040,h6041,h6042,h6043,h6044,h6045,h6046,h6047,h6048,h6049,h6050,h6051,h6052⟩
  refine ⟨final,he,?_,?_,?_,?_,?_⟩
  · simp_all only [CacheValues,cachePairs,List.forall_mem_cons,List.forall_mem_nil,Prod.fst,Prod.snd,
      inputU,inputV,inputNodes,inputEnd,principal,upper,lower,lowerRight,
      leftV,rightV,firstBase,firstData,secondInverse,NLAStructuredInverseDFSLayout.childBase,nodeSpan,
      NLAStructuredInverseSchurProgram.liveEnd,NLAStructuredInverseSchurProgram.schurBase,
      NLAStructuredInverseSchurProgram.correction,NLAStructuredInverseSchurProgram.lowerSolve,
      NLAStructuredInverseSchurProgram.upperSolve,NLAStructuredInverseSchurProgram.schurV,
      NLAStructuredInverseSchurProgram.schurU,NLAStructuredInverseSchurProgram.rightFactor,
      NLAStructuredInverseSchurProgram.leftFactor,NLAStructuredInverseSchurProgram.thinWords,
      NLAStructuredInverseSchurProgram.squareWords,Nat.add_assoc,Nat.add_zero,Nat.zero_add,
      Nat.add_sub_cancel_left,and_true,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] <;> simp
  · rw [←hFinal,run_memory]
  · rw [←hFinal,run_reals]
  · intro i hlo hhi
    exact hi i (Or.inl (by omega))
  · intro i hlo
    exact hi i (Or.inr (by omega))

end NLAStructuredInverseDFSLayoutProgram
