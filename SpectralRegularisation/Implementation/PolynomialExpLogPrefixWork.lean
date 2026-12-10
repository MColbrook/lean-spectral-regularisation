module

public import SpectralRegularisation.Implementation.PolynomialExpStateWork

@[expose] public section

noncomputable section
namespace NLAPolynomialExpLogPrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
open NLAPolynomialExpProgram NLAPolynomialExpSetup NLAPolynomialExpLayout
open NLAPolynomialExpState NLAPolynomialExpNonlinearCalls

theorem log_prefix_execution (k d B : ℕ) (hk : 2≤k) (f : Polynomial ℂ)
    (hf : f.degree<((2^d:ℕ):WithBot ℕ)) (hf0 : f.coeff 0=1)
    (s : MachineState) (hpc : s.pc=address k 10) (hData : RoundData k d B s)
    (hWords : ∀ i<2^d, readComplex s.memory (currentBase (2^d) B) i=f.coeff i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 12 ∧
      ticks≤NLAPolynomialLogExecution.logClock k (2^d) (2^d)+8 ∧
      (∀ i<2^d, readComplex final.memory (logBase (2^d) B) i=
        (PowerSeries.trunc (2^d) (PowerSeries.logOf (f : PowerSeries ℂ))).coeff i) ∧
      (∀ z, z<logBase (2^d) B ∨ workspaceEnd k (2^d) B≤z → final.memory z=s.memory z) ∧
      (∀ r, 5000≤r → r≤5020 → final.indices r=s.indices r) ∧
      (∀ r, 5050≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  let P := 2^d
  let args := prepared k 10 11 logAssignments s
  have heArgs : execute (rootProgram k) 7 s=some args :=
    setup_execution k 10 11 logAssignments (by decide) rfl s hpc
  have hValues := round_values {s with pc := 0}
  have hArgsCount : args.indices 0=P := hValues.1.trans hData.capacity
  have hArgsTarget : args.indices 1=P := hValues.2.1.trans hData.capacity
  have hArgsSource : args.indices 15=currentBase P B := hValues.2.2.1.trans hData.currentPointer
  have hArgsOutput : args.indices 16=logBase P B := hValues.2.2.2.1.trans hData.logPointer
  have hArgsWorkspace : args.indices 17=logWorkspace k P B := hValues.2.2.2.2.1.trans hData.logWorkspacePointer
  have hmArgs : args.memory=s.memory := setup_memory k 10 11 logAssignments s
  have hiArgs (r : ℕ) (hLo : 5000≤r) (hHi : r≤5020) : args.indices r=s.indices r := by
    by_cases hr : r=5019
    · subst r;exact setup_counter_frame k 10 11 logAssignments s (by simp)
    · exact setup_data_frame k 10 11 logAssignments s (by simp) r hLo hHi hr
  have hBefore := logarithm_before_workspace k P B
  have hEnd : logBase P B+2*P≤workspaceEnd k P B := by
    dsimp [logBase,workspaceEnd]
    have hMul := Nat.mul_le_mul_right P (show 6≤201*k+28 by omega)
    omega
  have hStart : logBase P B≤logWorkspace k P B := by omega
  have hSeparate : currentBase P B+2*P≤logBase P B := (layout_order k P B).2.1.le
  obtain ⟨tl,final,heLog,hpcFinal,htLog,hw,hm,hi,hr⟩ :=
    logarithm_execution k d (currentBase P B) (logBase P B) (logWorkspace k P B) hk
      hBefore.1 hBefore.2 (Or.inl hSeparate) f hf hf0 args rfl hArgsCount hArgsTarget hArgsSource
      hArgsOutput hArgsWorkspace (by simpa only [hmArgs] using hWords)
  have hFrame : ∀ z, z<logBase P B ∨ workspaceEnd k P B≤z → final.memory z=s.memory z := by
    intro z hz
    have hOutput : z<logBase P B ∨ logBase P B+2*P≤z := by
      rcases hz with hz|hz
      · exact Or.inl hz
      · exact Or.inr (hEnd.trans hz)
    have hWork : z<logWorkspace k P B ∨ NLAPolynomialLogLayout.workspaceEnd k P (logWorkspace k P B)≤z := by
      rw [log_end_eq]
      rcases hz with hz|hz
      · exact Or.inl (hz.trans_le hStart)
      · exact Or.inr hz
    exact (hm z hOutput hWork).trans (congrFun hmArgs z)
  refine ⟨7+tl,final,?_,hpcFinal,by omega,hw,hFrame,?_,?_,?_⟩
  · rw [execute_add,heArgs,Option.bind_some,heLog]
  · intro r hLo hHi
    exact (hi r (by omega)).trans (hiArgs r hLo hHi)
  · intro r hLo
    exact (hi r (by omega)).trans
      (setup_high_frame k 10 11 logAssignments s (by simp) r hLo)
  · intro r hLo
    exact (hr r hLo).trans (congrFun (setup_registers k 10 11 logAssignments s) r)

end NLAPolynomialExpLogPrefix
