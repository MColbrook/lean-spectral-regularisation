module

public import SpectralRegularisation.Implementation.BalancedRecoveryExpReverseProgramWork

@[expose] public section

/-! Actual concrete-Toom finite exp and charged padded coefficient reversal. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryExpReverseExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLABalancedRecoveryStageSequence NLABalancedRecoveryExpReverseProgram

theorem expEntry_correct (radix k B : ℕ) (hRadix : 2 ≤ radix)
    (g : ℂ[X]) (hg : g.degree < ((k+1:ℕ):WithBot ℕ)) (hg0 : g.coeff 0=0)
    (s : MachineState) (hpc : s.pc=0) (hk : s.indices 32009=k) (hB : s.indices 16=B)
    (hWords : ∀ i<k+1,readComplex s.memory B i=g.coeff i) :
    ∃ te final,execute (expEntry radix) (13+1+te) s=some final ∧ Halted (expEntry radix) final ∧
      te ≤ NLAPolynomialExpExecution.expClock radix (k+1) (k+1) ∧
      final.indices 0=k+1 ∧ final.indices 16=B+2*(k+1) ∧ final.indices 5018=workspaceEnd radix k B ∧
      final.indices 32022=k+1 ∧ final.indices 32024=B ∧ final.indices 32025=B+2*(k+1) ∧
      final.indices 32013=0 ∧
      (∀ i<k+1,readComplex final.memory (B+2*(k+1)) i=
        (PowerSeries.trunc (k+1) (NLAFormalLogExp.expOf (g:PowerSeries ℂ))).coeff i) ∧
      (∀ x,x<B ∨ workspaceEnd radix k B ≤ x → final.memory x=s.memory x) ∧
      (∀ i,5050 ≤ i → i∉[32013,32014,32015,32022,32023,32024,32025,32026] → final.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → final.registers i=s.registers i) := by
  let a:=run expAssignments {s with pc:=0}
  obtain ⟨hAM,hAN,hAS,hAO,hAB,hAZ,hAK,hACache,hAOut,hAMemory,hAReals,hAIndices⟩:=
    exp_setup_values k B s hk hB
  obtain ⟨hARun,hAHalt,_⟩:=program_correct expAssignments {s with pc:=0} rfl
  have hs0 : {s with pc:=0}=s := by rw [←hpc]
  have hARun' : execute (program expAssignments) 13 s=some a := by
    simpa only [a,hs0,assignment_lengths.1] using hARun
  have hInput : ∀ i<k+1,readComplex a.memory B i=g.coeff i := by rw [hAMemory];exact hWords
  obtain ⟨te,x,hERun,hEHalt,hEPc,hEClock,hECount,hEOutput,hECap,hEFront,
      hCapM,hCapN,hCapPos,hCapUpper,hEWords,hEInput,hEMemory,hEIndices,hEReals⟩:=
    NLAPolynomialExpExecution.rootProgram_correct radix (k+1) (k+1) B (B+2*(k+1)) (B+4*(k+1))
      hRadix (by omega) (by omega) (Or.inl (by omega)) g hg hg0 {a with pc:=0} rfl
      hAM hAN hAS hAO hAB hInput
  have hW : NLAPolynomialExpLayout.workspaceEnd radix (2^(Nat.clog 2 (max (k+1) (k+1))))
      (B+4*(k+1))=workspaceEnd radix k B := by simp only [max_self,workspaceEnd]
  have hFront : x.indices 5018=workspaceEnd radix k B := hEFront.trans hW
  have hDW : B+4*(k+1) ≤ workspaceEnd radix k B := Nat.le_add_right _ _
  have he:=execute_sequence (program expAssignments) (NLAPolynomialExpProgram.rootProgram radix)
    s a x 13 te hARun' hAHalt hERun
  let final:=relocateState (program expAssignments).length x
  refine ⟨te,final,he,halted_sequence _ _ x hEHalt,hEClock,hECount,hEOutput,hFront,
    (hEIndices _ (by decide)).trans hAK,(hEIndices _ (by decide)).trans hACache,
    (hEIndices _ (by decide)).trans hAOut,(hEIndices _ (by decide)).trans hAZ,hEWords,?_,?_,?_⟩
  · intro addr haddr
    change x.memory addr=s.memory addr
    have h1 : addr<B+2*(k+1) ∨ B+2*(k+1)+2*(k+1) ≤ addr := by omega
    have h2 : addr<B+4*(k+1) ∨
        NLAPolynomialExpLayout.workspaceEnd radix (2^(Nat.clog 2 (max (k+1) (k+1)))) (B+4*(k+1)) ≤ addr := by
      rw [hW]
      omega
    rw [hEMemory addr h1 h2,hAMemory]
  · intro j hj hnot
    have hj0 : j≠0 := by omega
    have hj1 : j≠1 := by omega
    have hj15 : j≠15 := by omega
    have hj16 : j≠16 := by omega
    have hj17 : j≠17 := by omega
    have ha : j∉[32013,32014,32015,32022,32024,32023,32025,32026,0,1,15,16,17] := by simp_all
    change x.indices j=s.indices j
    rw [hEIndices j hj,hAIndices j ha]
  · intro j hj
    change x.registers j=s.registers j
    rw [hEReals j hj,hAReals]

theorem rootProgram_correct (radix k B : ℕ) (hRadix : 2 ≤ radix)
    (g : ℂ[X]) (hg : g.degree < ((k+1:ℕ):WithBot ℕ)) (hg0 : g.coeff 0=0)
    (s : MachineState) (hpc : s.pc=0) (hk : s.indices 32009=k) (hB : s.indices 16=B)
    (hWords : ∀ i<k+1,readComplex s.memory B i=g.coeff i) :
    ∃ ticks final,execute (rootProgram radix) ticks s=some final ∧ Halted (rootProgram radix) final ∧
      ticks ≤ rootClock radix k ∧ final.indices 0=k+1 ∧ final.indices 16=B ∧
      final.indices 17=workspaceEnd radix k B ∧
      (∀ i<k+1,readComplex final.memory B i=
        (Polynomial.reflect k (PowerSeries.trunc (k+1) (NLAFormalLogExp.expOf (g:PowerSeries ℂ)))).coeff i) ∧
      (∀ x,x<B ∨ workspaceEnd radix k B ≤ x → final.memory x=s.memory x) ∧
      (∀ i,5050 ≤ i → i∉[32013,32014,32015,32022,32023,32024,32025,32026,32027] →
        final.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨te,x,hEntry,hEntryHalt,hEClock,hECount,hEOutput,hFront,hXK,hXB,hXOut,hXZ,
      hEWords,hEMemory,hEIndices,hEReals⟩:=expEntry_correct radix k B hRadix g hg hg0 s hpc hk hB hWords
  let iState:=x
  have hDW : B+4*(k+1) ≤ workspaceEnd radix k B := Nat.le_add_right _ _
  let bState:=run reverseAssignments {iState with pc:=0}
  obtain ⟨hBK,hBSource,hBOutput,hBFront,hBMemory,hBReals,hBIndices⟩:=
    reverse_setup_values (k+1) B (workspaceEnd radix k B) iState hXK hXB hXOut hFront hXZ
  obtain ⟨hBRun,hBHalt,_⟩:=program_correct reverseAssignments {iState with pc:=0} rfl
  let H:=PowerSeries.trunc (k+1) (NLAFormalLogExp.expOf (g:PowerSeries ℂ))
  have hHWords : ∀ j<k+1,readComplex bState.memory (B+2*(k+1)) j=H.coeff j := by
    rw [hBMemory]
    exact hEWords
  have hSeparate : Disjoint (Set.Ico (B+2*(k+1)) (B+2*(k+1)+2*(k+1)))
      (Set.Ico B (B+2*(k+1))) := by
    apply Set.disjoint_left.mpr
    intro addr h1 h2
    simp only [Set.mem_Ico] at h1 h2
    omega
  obtain ⟨v,hRRun,hRHalt,hRPc,hR⟩:=
    NLAPolynomialReverseMachine.reverseProgram_correct (k+1) (B+2*(k+1)) B H {bState with pc:=0}
      hSeparate rfl hBK hBSource hBOutput hHWords
  have hReverse:=execute_sequence (program reverseAssignments) NLAPolynomialReverseMachine.reverseProgram
    {iState with pc:=0} bState v 4 (11*(k+1)+7)
    (by simpa only [assignment_lengths.2.1] using hBRun) hBHalt hRRun
  let w:=relocateState (program reverseAssignments).length v
  have hReverseHalt : Halted reverseEntry w:=halted_sequence _ _ v hRHalt
  have hBody:=execute_sequence (expEntry radix) reverseEntry s iState w
    (13+1+te) (4+1+(11*(k+1)+7)) hEntry hEntryHalt hReverse
  let cState:=relocateState (expEntry radix).length w
  have hBodyHalt : Halted (sequenceProgram (expEntry radix) reverseEntry) cState:=halted_sequence _ _ w hReverseHalt
  have hCK : cState.indices 32022=k+1 := (hR.indices _ (by decide)).trans
    ((hBIndices _ (by decide)).trans hXK)
  have hCB : cState.indices 32024=B := (hR.indices _ (by decide)).trans
    ((hBIndices _ (by decide)).trans hXB)
  have hCF : cState.indices 32027=workspaceEnd radix k B := (hR.indices _ (by decide)).trans hBFront
  have hCZ : cState.indices 32013=0 := (hR.indices _ (by decide)).trans
    ((hBIndices _ (by decide)).trans hXZ)
  let f:=run finishAssignments {cState with pc:=0}
  obtain ⟨hFCount,hFBase,hFFront,hFMemory,hFReals,hFIndices⟩:=
    finish_setup_values (k+1) B (workspaceEnd radix k B) cState hCK hCB hCF hCZ
  obtain ⟨hFRun,hFHalt,_⟩:=program_correct finishAssignments {cState with pc:=0} rfl
  have hAll:=execute_sequence (sequenceProgram (expEntry radix) reverseEntry) (program finishAssignments)
    s cState f ((13+1+te)+1+(4+1+(11*(k+1)+7))) 3 hBody hBodyHalt
    (by simpa only [assignment_lengths.2.2] using hFRun)
  let final:=relocateState (sequenceProgram (expEntry radix) reverseEntry).length f
  refine ⟨_,final,hAll,halted_sequence _ _ f hFHalt,?_,hFCount,hFBase,hFFront,?_,?_,?_,?_⟩
  · unfold rootClock
    omega
  · intro j hj
    change readComplex f.memory B j=_
    rw [hFMemory]
    change readComplex v.memory B j=_
    have hsupp := NLANewtonDivisionAlgebra.reflect_support (k+1) H (by omega)
      (PowerSeries.degree_trunc_lt _ _)
    have heq:=NLANewtonReciprocal.truncate_eq_self (k+1) (Polynomial.reflect (k+1-1) H) hsupp
    simp only [Nat.add_sub_cancel_right] at heq
    have hWord:=hR.coefficients j hj
    simp only [Nat.add_sub_cancel_right] at hWord
    rw [heq] at hWord
    exact hWord
  · intro addr haddr
    change f.memory addr=s.memory addr
    rw [hFMemory]
    change v.memory addr=s.memory addr
    rw [hR.memory addr (by omega),hBMemory]
    change x.memory addr=s.memory addr
    exact hEMemory addr haddr
  · intro j hj hnot
    have hj0 : j≠0 := by omega
    have hj1 : j≠1 := by omega
    have hj15 : j≠15 := by omega
    have hj16 : j≠16 := by omega
    have hj17 : j≠17 := by omega
    have hf : j∉[0,16,17] := by simp_all
    have hb : j∉[32027,0,15,16] := by simp_all
    have ha : j∉[32013,32014,32015,32022,32024,32023,32025,32026,0,1,15,16,17] := by simp_all
    change f.indices j=s.indices j
    rw [hFIndices j hf]
    change v.indices j=s.indices j
    rw [hR.indices j (by omega),hBIndices j hb]
    change x.indices j=s.indices j
    have he : j∉[32013,32014,32015,32022,32023,32024,32025,32026] := by simp_all
    exact hEIndices j hj he
  · intro j hj
    change f.registers j=s.registers j
    rw [hFReals]
    change v.registers j=s.registers j
    rw [hR.registers j (by omega),hBReals]
    change x.registers j=s.registers j
    exact hEReals j hj

end NLABalancedRecoveryExpReverseExecution
end
