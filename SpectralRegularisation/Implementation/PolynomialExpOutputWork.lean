module

public import SpectralRegularisation.Implementation.PolynomialExpInitialLayoutWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
namespace NLAPolynomialExpOutput
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial NLANewtonReciprocal
open NLAPolynomialExpProgram NLAPolynomialExpLayout NLAPolynomialExpState
open NLAPolynomialExpSetup NLAPolynomialExpProjection NLAPolynomialExpPrimitiveCalls

theorem output_execution (k d M N source output B : ℕ) (f : Polynomial ℂ)
    (hBefore : output+2*N≤B) (hNP : N≤2^d)
    (s : MachineState) (hpc : s.pc=address k 24) (hInput : InputData M N source output B s)
    (hRound : RoundData k d B s)
    (hWords : ∀ i<2^d, readComplex s.memory (currentBase (2^d) B) i=f.coeff i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 27 ∧
      ticks≤19*N+38 ∧ final.indices 0=N ∧ final.indices 16=output ∧
      (∀ i<N, readComplex final.memory output i=(truncate N f).coeff i) ∧
      (∀ z, z<output ∨ output+2*N≤z → final.memory z=s.memory z) ∧
      (∀ r, 5000≤r → r≤5020 → final.indices r=s.indices r) ∧
      (∀ r, 5050≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  let P := 2^d
  let F := currentBase P B
  let a := prepared k 24 25 finalPadAssignments s
  have heA : execute (rootProgram k) 6 s=some a := setup_execution k 24 25 finalPadAssignments (by decide) rfl s hpc
  have hmA : a.memory=s.memory := setup_memory k 24 25 finalPadAssignments s
  have hiA (r : ℕ) (hLo : 5000≤r) (hHi : r≤5020) : a.indices r=s.indices r := by
    apply setup_index
    simp [finalPadAssignments,NLANaturalIndexCode.destination]
    omega
  have hv := small_values {s with pc := 0}
  have hCount : a.indices 0=N := hv.2.2.2.2.2.1.trans hInput.targetCount
  have hPrefix : a.indices 1=N := hv.2.2.2.2.2.2.1.trans hInput.targetCount
  have hSource : a.indices 16=F := hv.2.2.2.2.2.2.2.1.trans hRound.currentPointer
  have hOutput : a.indices 17=output := hv.2.2.2.2.2.2.2.2.1.trans hInput.outputPointer
  have hSeparate : output+2*N≤F := hBefore.trans (by dsimp [F,currentBase];omega)
  obtain ⟨tp,padded,hePad,hpcPad,htPad,hCountPad,hwPad,hmPad,hiPad,hrPad⟩ :=
    pad_execution k 25 26 N N F output (by decide) rfl f le_rfl (Or.inl hSeparate) a
      (prepared_pc k 24 25 finalPadAssignments s) hCount hPrefix hSource hOutput
      (by intro i hi;rw [hmA];exact hWords i (hi.trans_le hNP))
  have hiPadded (r : ℕ) (hLo : 5000≤r) (hHi : r≤5020) : padded.indices r=s.indices r :=
    (hiPad r (by omega)).trans (hiA r hLo hHi)
  let final := prepared k 26 27 returnAssignments padded
  have heReturn : execute (rootProgram k) 4 padded=some final := setup_execution k 26 27 returnAssignments (by decide) rfl padded hpcPad
  have hmReturn : final.memory=padded.memory := setup_memory k 26 27 returnAssignments padded
  have hReturn := small_values {padded with pc := 0}
  have hFinalCount : final.indices 0=N := hReturn.2.2.2.2.2.2.2.2.2.1.trans
    ((hiPadded 5001 (by decide) (by decide)).trans hInput.targetCount)
  have hFinalOutput : final.indices 16=output := hReturn.2.2.2.2.2.2.2.2.2.2.trans
    ((hiPadded 5003 (by decide) (by decide)).trans hInput.outputPointer)
  refine ⟨6+(tp+4),final,?_,prepared_pc k 26 27 returnAssignments padded,by omega,hFinalCount,hFinalOutput,?_,?_,?_,?_,?_⟩
  · rw [execute_add,heA,Option.bind_some,execute_add,hePad,Option.bind_some,heReturn]
  · simpa only [hmReturn] using hwPad
  · intro z hz;exact (congrFun hmReturn z).trans ((hmPad z hz).trans (congrFun hmA z))
  · intro r hLo hHi
    have hx : final.indices r=padded.indices r := by
      apply setup_index
      simp [returnAssignments,NLANaturalIndexCode.destination]
      omega
    exact hx.trans (hiPadded r hLo hHi)
  · intro r hr;exact (setup_high_frame k 26 27 returnAssignments padded (by simp) r hr).trans
      ((hiPad r (by omega)).trans (setup_high_frame k 24 25 finalPadAssignments s (by simp) r hr))
  · intro r hr;exact (congrFun (setup_registers k 26 27 returnAssignments padded) r).trans
      ((hrPad r (by omega)).trans (congrFun (setup_registers k 24 25 finalPadAssignments s) r))

end NLAPolynomialExpOutput
