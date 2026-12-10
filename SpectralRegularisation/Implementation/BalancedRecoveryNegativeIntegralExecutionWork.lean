module

public import SpectralRegularisation.Implementation.BalancedRecoveryNegativeIntegralProgramWork

@[expose] public section

/-! Complete ordinary-row execution of the negative integral stage. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryNegativeIntegralExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLABalancedRecoveryStageSequence NLABalancedRecoveryNegativeIntegralProgram

theorem rootProgram_correct (k source B : ℕ) (p : ℂ[X])
    (hSeparate : source+2*(k+1) ≤ B) (s : MachineState) (hpc : s.pc=0)
    (hk : s.indices 32009=k) (hSource : s.indices 16=source) (hB : s.indices 17=B)
    (hWords : ∀ i<k+1,readComplex s.memory source i=p.coeff i) :
    ∃ ticks final,execute rootProgram ticks s=some final ∧ Halted rootProgram final ∧
      ticks ≤ 32*k+59 ∧ final.indices 0=k+1 ∧ final.indices 16=B ∧
      final.indices 17=B+2*(k+1) ∧
      (∀ i<k+1,readComplex final.memory B i=(-NLAPolynomialPrefixIntegral.integratePrefix k p.divX).coeff i) ∧
      (∀ x,x<B ∨ B+2*(k+1) ≤ x → final.memory x=s.memory x) ∧
      (∀ i,7 ≤ i → i∉[32013,32014,32015,32020,32021,32022,32023,15,16,17] →
        final.indices i=s.indices i) ∧
      (∀ i,10 ≤ i → final.registers i=s.registers i) := by
  let a:=run integrationAssignments {s with pc:=0}
  obtain ⟨hAK,hAS,hAB,hAZ,hAOne,hATwo,hSavedS,hSavedB,hAMemory,hAReals,hAIndices⟩:=
    integration_setup_values k source B s hk hSource hB
  obtain ⟨hARun,hAHalt,_⟩:=program_correct integrationAssignments {s with pc:=0} rfl
  have hs0 : {s with pc:=0}=s := by rw [←hpc]
  have hARun' : execute (program integrationAssignments) 8 s=some a := by
    simpa only [a,hs0,assignment_lengths.1] using hARun
  have hTail : ∀ i<k,readComplex a.memory (source+2) i=p.divX.coeff i := by
    intro i hi
    rw [hAMemory,read_tail,hWords (i+1) (by omega),coeff_divX]
  obtain ⟨hDegree,ti,x,hIRun,hIHalt,hIPc,hIClock,hICount,hIWords,hIMemory,hIIndices,hIReals⟩:=
    NLAPolynomialIntegrationProgram.integrationProgram_polynomial_correct k (source+2) B p.divX
      (Or.inl (by omega)) {a with pc:=0} rfl hAK hAS hAB hTail
  have hIntegration:=execute_sequence (program integrationAssignments)
    NLAPolynomialIntegrationMachine.integrationProgram s a x 8 ti hARun' hAHalt hIRun
  let iState:=relocateState (program integrationAssignments).length x
  have hIntegrationHalt : Halted integrationEntry iState:=halted_sequence _ _ x hIHalt
  have hXB : iState.indices 32021=B := (hIIndices _ (by decide)).trans hSavedB
  have hXZ : iState.indices 32013=0 := (hIIndices _ (by decide)).trans hAZ
  have hXTwo : iState.indices 32015=2 := (hIIndices _ (by decide)).trans hATwo
  let bState:=run scaleAssignments {iState with pc:=0}
  obtain ⟨hBBase,hBCount,hBMemory,hBReals,hBIndices⟩:=
    scale_setup_values (k+1) B iState hICount hXB hXZ
  obtain ⟨hBRun,hBHalt,_⟩:=program_correct scaleAssignments {iState with pc:=0} rfl
  let u:=scalarState {bState with pc:=0}
  obtain ⟨hURun,hUHalt,hUMemory,hUIndices,hULead,hUReals⟩:=
    negativeScalarProgram_correct {bState with pc:=0} rfl
  have hUIntMemory : u.memory=x.memory := hBMemory
  have hUIntIndices : u.indices=bState.indices := rfl
  have hUWords : ∀ j<k+1,readComplex u.memory B j=
      (NLAPolynomialPrefixIntegral.integratePrefix k p.divX).coeff j := by
    rw [hUIntMemory]
    exact hIWords
  obtain ⟨v,hVRun,hVHalt,hVPc,hVCount,hVFront,hVCounter,hVLead,hVWords,hVDegree,hVExact,
      hVMemory,hVIndices,hVReals,hVZero,hVOne⟩:=
    NLAComplexPolynomialScale.scaleProgram_correct (k+1) B
      (NLAPolynomialPrefixIntegral.integratePrefix k p.divX) (-1) {u with pc:=0} rfl
      hBBase hBCount hULead (Or.inr (by norm_num)) hDegree hUWords
  have hSigned:=execute_sequence negativeScalarProgram NLAComplexPolynomialScale.scaleProgram
    {bState with pc:=0} u v 2 (18*(k+1)+7) hURun hUHalt hVRun
  let qState:=relocateState negativeScalarProgram.length v
  have hSignedHalt : Halted (sequenceProgram negativeScalarProgram NLAComplexPolynomialScale.scaleProgram)
      qState:=halted_sequence _ _ v hVHalt
  have hSign:=execute_sequence (program scaleAssignments)
    (sequenceProgram negativeScalarProgram NLAComplexPolynomialScale.scaleProgram)
    {iState with pc:=0} bState qState 2 (2+1+(18*(k+1)+7))
    (by simpa only [assignment_lengths.2.1] using hBRun) hBHalt hSigned
  let w:=relocateState (program scaleAssignments).length qState
  have hSignHalt : Halted signEntry w:=halted_sequence _ _ qState hSignedHalt
  have hBody:=execute_sequence integrationEntry signEntry s iState w
    (8+1+ti) (2+1+(2+1+(18*(k+1)+7))) hIntegration hIntegrationHalt hSign
  let cState:=relocateState integrationEntry.length w
  have hBodyHalt : Halted (sequenceProgram integrationEntry signEntry) cState:=halted_sequence _ _ w hSignHalt
  have hCCount : cState.indices 0=k+1 := hVZero.trans ((hBIndices 0 (by decide)).trans hICount)
  have hCB : cState.indices 32021=B := (hVIndices _ (by decide)).trans
    ((hBIndices _ (by decide)).trans hXB)
  have hCZ : cState.indices 32013=0 := (hVIndices _ (by decide)).trans
    ((hBIndices _ (by decide)).trans hXZ)
  have hCTwo : cState.indices 32015=2 := (hVIndices _ (by decide)).trans
    ((hBIndices _ (by decide)).trans hXTwo)
  let f:=run finishAssignments {cState with pc:=0}
  obtain ⟨hFCount,hFBase,hFFront,hFCountCache,hFMemory,hFReals,hFIndices⟩:=
    finish_setup_values (k+1) B cState hCCount hCB hCZ hCTwo
  obtain ⟨hFRun,hFHalt,_⟩:=program_correct finishAssignments {cState with pc:=0} rfl
  have hAll:=execute_sequence (sequenceProgram integrationEntry signEntry) (program finishAssignments)
    s cState f ((8+1+ti)+1+(2+1+(2+1+(18*(k+1)+7)))) 4 hBody hBodyHalt
    (by simpa only [assignment_lengths.2.2] using hFRun)
  let final:=relocateState (sequenceProgram integrationEntry signEntry).length f
  refine ⟨_,final,hAll,halted_sequence _ _ f hFHalt,?_,hFCount,hFBase,hFFront,?_,?_,?_,?_⟩
  · omega
  · intro j hj
    change readComplex f.memory B j=_
    rw [hFMemory]
    change readComplex v.memory B j=_
    simpa only [negative_scaled_polynomial] using hVWords j hj
  · intro addr haddr
    change f.memory addr=s.memory addr
    rw [hFMemory]
    change v.memory addr=s.memory addr
    rw [hVMemory addr haddr,hUIntMemory,hIMemory addr haddr,hAMemory]
  · intro j hj hnot
    have hj0 : j≠0 := by omega
    have hf : j∉[32022,32023,17,16] := by simp_all
    have hb : j∉[15,16] := by simp_all
    have ha : j∉[32013,32014,32015,32020,32021,0,15,16] := by simp_all
    change f.indices j=s.indices j
    rw [hFIndices j hf]
    change v.indices j=s.indices j
    rw [hVIndices j hj]
    change bState.indices j=s.indices j
    rw [hBIndices j hb]
    change x.indices j=s.indices j
    rw [hIIndices j hj,hAIndices j ha]
  · intro j hj
    change f.registers j=s.registers j
    rw [hFReals]
    change v.registers j=s.registers j
    rw [hVReals j (by omega),hUReals j hj,hBReals]
    change x.registers j=s.registers j
    rw [hIReals j (by omega),hAReals]

end NLABalancedRecoveryNegativeIntegralExecution
end
