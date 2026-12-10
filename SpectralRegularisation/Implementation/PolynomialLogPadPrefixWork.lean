module

/- Raw coefficients to both computed equal-capacity product operands.
   Padded derivative and Newton reciprocal are derived, never supplied. -/
public import SpectralRegularisation.Implementation.PolynomialLogReciprocalPrefixWork

@[expose] public section

noncomputable section
namespace NLAPolynomialLogPadPrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial NLANewtonReciprocal
open NLAPolynomialLogProgram NLAPolynomialLogSetup NLAPolynomialLogCalls NLAPolynomialLogState
open NLAPolynomialLogLayout

theorem prefix_execution (k M N source output B : ℕ) (hk : 2≤k)
    (hBefore : source+2*M≤B) (f : Polynomial ℂ) (hf : f.degree<(M:WithBot ℕ)) (hf0 : f.coeff 0=1)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 0=M) (hN : s.indices 1=N)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) (hB : s.indices 17=B)
    (hWords : ∀ i<M, readComplex s.memory source i=f.coeff i) :
    let P := NLATruncatedReciprocalMachine.workCapacity M N
    let K := Nat.clog 2 (max M N)
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 6 ∧
      ticks ≤ K*(2*NLAToomRootExecution.rootClock k P+48*P+102)+70*P+3*K+192 ∧
      PadData k M N source output B P final ∧ M≤P ∧ N≤P ∧ 0<P ∧ P<2*max 1 (max M N) ∧
      f.derivative.degree<((P-1:ℕ):WithBot ℕ) ∧
      (∀ i<P, readComplex final.memory (padBase k P B) i=f.derivative.coeff i) ∧
      (∀ i<P, readComplex final.memory (B+2*P) i=(inverseApprox f K).coeff i) ∧
      (∀ z, z<B ∨ productBase k P B≤z → final.memory z=s.memory z) ∧
      (∀ r, 4530≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  let P := NLATruncatedReciprocalMachine.workCapacity M N
  let K := Nat.clog 2 (max M N)
  let D := derivativeBase k P B
  let E := padBase k P B
  let Q := productBase k P B
  obtain ⟨tp,reciprocal,heRec,hpcRec,htRec,hInput,hP,hMP,hNP,hPositive,hUpper,hF,hInverse,hmRec,hiRec,hrRec⟩ :=
    NLAPolynomialLogReciprocalPrefix.prefix_execution k M N source output B hk hBefore f hf hf0
      s hpc hM hN hSource hOutput hB hWords
  have hGeometry := layout_order k P B
  change B+2*P≤D ∧ D+2*(P-1)≤E ∧ E+2*P=Q ∧ B+4*P≤Q at hGeometry
  have hGEnd : B+4*P≤D := by dsimp [D,derivativeBase];nlinarith
  have hDend : B+10*P+NLAToomRootExecution.scratchWords k P=D := reciprocal_end_eq_derivativeBase k P B
  let args := prepared k 2 3 (derivativeAssignments k) reciprocal
  have heArgs : execute (rootProgram k) 10 reciprocal=some args :=
    setup_execution k 2 3 (derivativeAssignments k) (by decide) rfl reciprocal hpcRec
  obtain ⟨hArgP,hArgTwo,hArgC,hArgD,hArgCount,hArgInput,hArgOutput⟩ :=
    derivative_values k {reciprocal with pc := 0}
  have hDvalue : reciprocal.indices 4504+reciprocal.indices 1024*(67*k+10)=D := by
    rw [hInput.workspace,hP]
    rfl
  have hDataArgs : InputData M N source output B args :=
    InputData.transfer M N source output B reciprocal args hInput
      (setup_input_frame k 2 3 (derivativeAssignments k) reciprocal (Or.inl rfl))
  have hPArgs : args.indices 4510=P := hArgP.trans hP
  have hDArgs : args.indices 4514=D := hArgD.trans hDvalue
  have hArgsMemory : args.memory=reciprocal.memory := setup_memory k 2 3 (derivativeAssignments k) reciprocal
  have hfP : f.degree<(P:WithBot ℕ) := hf.trans_le (by exact_mod_cast hMP)
  obtain ⟨hDerivativeDegree,td,derivative,heDer,hpcDer,htDer,hCountDer,hDerivative,hmDer,hiDer,hrDer⟩ :=
    derivative_execution k P B D f hfP hGeometry.1 args rfl (hArgCount.trans hP)
      (hArgInput.trans hInput.workspace) (hArgOutput.trans hDvalue)
      (by simpa only [hArgsMemory] using hF)
  have hDataDer : InputData M N source output B derivative :=
    InputData.transfer M N source output B args derivative hDataArgs (by intro r hLo hHi;exact hiDer r (by omega))
  have hPDer : derivative.indices 4510=P := (hiDer 4510 (by decide)).trans hPArgs
  have hTwoDer : derivative.indices 4511=2 := (hiDer 4511 (by decide)).trans hArgTwo
  have hDDer : derivative.indices 4514=D := (hiDer 4514 (by decide)).trans hDArgs
  have hInvDer : ∀ i<P, readComplex derivative.memory (B+2*P) i=(inverseApprox f K).coeff i := by
    intro i hi
    have hFrame := NLAPolynomialPadCopy.readComplex_congr (memory := derivative.memory) (memory' := args.memory)
      (B+2*P) i (hmDer _ (Or.inl (by omega))) (hmDer _ (Or.inl (by omega)))
    exact hFrame.trans (by rw [hArgsMemory];exact hInverse i hi)
  let padArgs := prepared k 4 5 padAssignments derivative
  have hePadArgs : execute (rootProgram k) 8 derivative=some padArgs :=
    setup_execution k 4 5 padAssignments (by decide) rfl derivative hpcDer
  obtain ⟨hTwice,hPad,hPrefixCount,hCapacity,hPadSource,hPadOutput⟩ :=
    pad_values {derivative with pc := 0} hTwoDer
  have hEvalue : derivative.indices 4514+2*derivative.indices 4510=E := by
    rw [hDDer,hPDer]
    rfl
  have hPadMemory : padArgs.memory=derivative.memory := setup_memory k 4 5 padAssignments derivative
  have hDataPadArgs : PadData k M N source output B P padArgs := {
    toInputData := InputData.transfer M N source output B derivative padArgs hDataDer
      (setup_input_frame k 4 5 padAssignments derivative (Or.inr (Or.inl rfl)))
    capacity := (setup_index k 4 5 4510 padAssignments derivative (by simp [padAssignments,NLANaturalIndexCode.destination])).trans hPDer
    two := (setup_index k 4 5 4511 padAssignments derivative (by simp [padAssignments,NLANaturalIndexCode.destination])).trans hTwoDer
    derivativePointer := (setup_index k 4 5 4514 padAssignments derivative (by simp [padAssignments,NLANaturalIndexCode.destination])).trans hDDer
    twice := hTwice.trans (congrArg (2*·) hPDer)
    padPointer := hPad.trans hEvalue }
  obtain ⟨tpad,final,hePad,hpcFinal,htPad,hCountFinal,hCoeffs,hmPad,hiPad,hrPad⟩ :=
    pad_execution k P (P-1) D E f.derivative hDerivativeDegree (by omega) hGeometry.2.1 padArgs rfl
      (hCapacity.trans hPDer) (hPrefixCount.trans hCountDer) (hPadSource.trans hDDer)
      (hPadOutput.trans hEvalue) (by simpa only [hPadMemory] using hDerivative)
  have hData : PadData k M N source output B P final :=
    PadData.transfer k M N source output B P padArgs final hDataPadArgs (by intro r hLo hHi;exact hiPad r (by omega))
  have hInvFinal : ∀ i<P, readComplex final.memory (B+2*P) i=(inverseApprox f K).coeff i := by
    intro i hi
    have hFrame := NLAPolynomialPadCopy.readComplex_congr (memory := final.memory) (memory' := padArgs.memory)
      (B+2*P) i (hmPad _ (Or.inl (by omega))) (hmPad _ (Or.inl (by omega)))
    exact hFrame.trans (by rw [hPadMemory];exact hInvDer i hi)
  refine ⟨tp+(10+(td+(8+tpad))),final,?_,hpcFinal,by omega,hData,hMP,hNP,hPositive,hUpper,
    hDerivativeDegree,hCoeffs,hInvFinal,?_,?_,?_⟩
  · rw [execute_add,heRec,Option.bind_some,execute_add,heArgs,Option.bind_some,
      execute_add,heDer,Option.bind_some,execute_add,hePadArgs,Option.bind_some,hePad]
  · intro z hz
    change z<B ∨ Q≤z at hz
    have hBD : B≤D := by have h := hGeometry.1;omega
    have hDE : D≤E := by have h := hGeometry.2.1;omega
    have hEQ := hGeometry.2.2.1
    have hE_le_Q : E≤Q := by omega
    have hDspanQ : D+2*(P-1)≤Q := hGeometry.2.1.trans hE_le_Q
    have hD_le_Q : D≤Q := hDE.trans hE_le_Q
    have hPadOutside : z<E ∨ E+2*P≤z :=
      hz.elim (fun h => Or.inl (h.trans_le (hBD.trans hDE))) (fun h => Or.inr (by rw [hEQ];exact h))
    have hDerOutside : z<D ∨ D+2*(P-1)≤z :=
      hz.elim (fun h => Or.inl (h.trans_le hBD)) (fun h => Or.inr (hDspanQ.trans h))
    have hRecOutside : z<B ∨ B+10*P+NLAToomRootExecution.scratchWords k P≤z :=
      hz.elim Or.inl (fun h => Or.inr (by rw [hDend];exact hD_le_Q.trans h))
    exact (hmPad z hPadOutside).trans ((congrFun hPadMemory z).trans
      ((hmDer z hDerOutside).trans ((congrFun hArgsMemory z).trans (hmRec z hRecOutside))))
  · intro r hLo
    exact (hiPad r (by omega)).trans ((setup_high_frame k 4 5 padAssignments derivative (Or.inr (Or.inr (Or.inl rfl))) r hLo).trans
      ((hiDer r (by omega)).trans ((setup_high_frame k 2 3 (derivativeAssignments k) reciprocal (Or.inr (Or.inl rfl)) r hLo).trans (hiRec r hLo))))
  · intro r hLo
    exact (hrPad r (by omega)).trans ((congrFun (setup_registers k 4 5 padAssignments derivative) r).trans
      ((hrDer r (by omega)).trans ((congrFun (setup_registers k 2 3 (derivativeAssignments k) reciprocal) r).trans (hrRec r hLo))))

end NLAPolynomialLogPadPrefix
