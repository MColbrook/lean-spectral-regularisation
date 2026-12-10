module

/- Complete fixed integer-parameter computation for the large-degree root
   branch. Existing charged quotient loops compute both floor/ceiling choices;
   proof-side Nat.div values and numerical inequalities are not RAM opcodes. -/
public import SpectralRegularisation.Implementation.RootSplitParameterSetupWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSplitParameterExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFixedNaturalQuotient
  NLARootSplitNumerics NLARootSplitParameterProgram NLARootSplitParameterSetup

theorem parameterProgram_correct (m : ℕ) (hm : 200<m) (s : MachineState)
    (hpc : s.pc=0) (hM : s.indices 0=m) :
    ∃ ticks final, execute parameterProgram ticks s=some final ∧ Halted parameterProgram final ∧
      final.pc=address 5 ∧ ticks=3*derivativeOrder m+3*lowerCount m+30 ∧ ticks ≤ 6*m+30 ∧
      final.indices 0=m+1 ∧ final.indices 1=derivativeOrder m ∧
      final.indices 4400=m ∧ final.indices 4401=lowerCount m ∧ final.indices 4402=upperCount m ∧
      final.indices 4403=derivativeOrder m ∧ final.indices 4404=derivativeDegree m ∧ final.indices 4405=dilation m ∧
      final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀ i∈[15,17,197], final.indices i=s.indices i) ∧
      (∀ i, 4420 ≤ i → final.indices i=s.indices i) := by
  let s0 := prepared 0 setupAssignments s
  have he0 : execute parameterProgram 8 s=some s0 :=
    setup_call 0 setupAssignments (by decide) rfl s (by simpa [address,blockLengths] using hpc)
  obtain ⟨hc0,hN0⟩ := setup_values m s hM
  obtain ⟨ta,qa,hA,hAHalt,hAPc,hAQ,hAR,hAMemory,hARegisters,hAIndices,hAClock,hABound⟩ :=
    quotientProgram_div_mod 20 (by decide) {s0 with pc:=0} rfl
  change qa.indices 66=s0.indices 64/20 at hAQ
  rw [hN0] at hAQ
  have hOrder : qa.indices 66=derivativeOrder m := hAQ
  change ta=3*(s0.indices 64/20)+5 at hAClock
  rw [hN0] at hAClock
  change ta=3*derivativeOrder m+5 at hAClock
  let s1 := returned 1 qa
  have he1 : execute parameterProgram (ta+1) s0=some s1 :=
    execute_call 1 (quotientProgram 20) (by decide) rfl s0 qa rfl ta hA hAHalt
  have hc1 : Cache m s1 := hc0.transfer m (by
    intro i hi;exact hAIndices i (by omega) (by omega) (by omega) (by omega))
  let s2 := prepared 2 middleAssignments s1
  have he2 : execute parameterProgram 5 s1=some s2 := setup_call 2 middleAssignments (by decide) rfl s1 rfl
  obtain ⟨hc2,hN2⟩ := middle_values m s1 hc1 hOrder
  obtain ⟨tb,qb,hB,hBHalt,hBPc,hBQ,hBR,hBMemory,hBRegisters,hBIndices,hBClock,hBBound⟩ :=
    quotientProgram_div_mod 50 (by decide) {s2 with pc:=0} rfl
  change qb.indices 66=s2.indices 64/50 at hBQ
  rw [hN2] at hBQ
  have hCount : qb.indices 66=lowerCount m := hBQ
  change tb=3*(s2.indices 64/50)+5 at hBClock
  rw [hN2] at hBClock
  change tb=3*lowerCount m+5 at hBClock
  let s3 := returned 3 qb
  have he3 : execute parameterProgram (tb+1) s2=some s3 :=
    execute_call 3 (quotientProgram 50) (by decide) rfl s2 qb rfl tb hB hBHalt
  have hc3 : MiddleCache m s3 := hc2.transfer m (by
    intro i hi;exact hBIndices i (by omega) (by omega) (by omega) (by omega))
  let final := prepared 4 returnAssignments s3
  have he4 : execute parameterProgram 5 s3=some final := setup_call 4 returnAssignments (by decide) rfl s3 rfl
  obtain ⟨hN,hL,hDegree,hG,hH,hOrderOut,hD,hS⟩ := return_values m s3 hc3 hCount
  have hTrace : execute parameterProgram (8+((ta+1)+(5+((tb+1)+5)))) s=some final := by
    rw [execute_add,he0,Option.bind_some,execute_add,he1,Option.bind_some,execute_add,he2,
      Option.bind_some,execute_add,he3,Option.bind_some]
    exact he4
  have hExact : 8+((ta+1)+(5+((tb+1)+5)))=3*derivativeOrder m+3*lowerCount m+30 := by omega
  have hBalanced := balanced_counts m hm
  have hOrderBound := derivative_order_bounds m hm
  refine ⟨_,final,hTrace,program_halted final rfl,rfl,hExact,by omega,
    hN,hL,hDegree,hG,hH,hOrderOut,hD,hS,?_,?_,?_,?_⟩
  · exact (prepared_memory 4 returnAssignments s3).trans (hBMemory.trans
      ((prepared_memory 2 middleAssignments s1).trans (hAMemory.trans (prepared_memory 0 setupAssignments s))))
  · exact (prepared_registers 4 returnAssignments s3).trans (hBRegisters.trans
      ((prepared_registers 2 middleAssignments s1).trans (hARegisters.trans (prepared_registers 0 setupAssignments s))))
  · intro i hi
    have hNot : i≠66 ∧ i≠67 ∧ i≠68 ∧ i≠69 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      omega
    have h0 : ∀ j∈[15,17,197], ∀ a∈setupAssignments, j≠destination a := by decide
    have h2 : ∀ j∈[15,17,197], ∀ a∈middleAssignments, j≠destination a := by decide
    have h4 : ∀ j∈[15,17,197], ∀ a∈returnAssignments, j≠destination a := by decide
    exact (prepared_index 4 returnAssignments s3 i (h4 i hi)).trans
      ((hBIndices i hNot.1 hNot.2.1 hNot.2.2.1 hNot.2.2.2).trans
      ((prepared_index 2 middleAssignments s1 i (h2 i hi)).trans
      ((hAIndices i hNot.1 hNot.2.1 hNot.2.2.1 hNot.2.2.2).trans
      (prepared_index 0 setupAssignments s i (h0 i hi)))))
  · intro i hi
    have h0 : ∀ a∈setupAssignments, destination a<4420 := by decide
    have h2 : ∀ a∈middleAssignments, destination a<4420 := by decide
    have h4 : ∀ a∈returnAssignments, destination a<4420 := by decide
    exact (prepared_high 4 returnAssignments s3 h4 i hi).trans
      ((hBIndices i (by omega) (by omega) (by omega) (by omega)).trans
      ((prepared_high 2 middleAssignments s1 h2 i hi).trans
      ((hAIndices i (by omega) (by omega) (by omega) (by omega)).trans
      (prepared_high 0 setupAssignments s h0 i hi))))

end NLARootSplitParameterExecution
end
