module

public import SpectralRegularisation.Implementation.PolynomialExpCapacityPrefixWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
namespace NLAPolynomialExpInitialLayout
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial NLANewtonReciprocal
open NLAPolynomialExpProgram NLAPolynomialExpSetup NLAPolynomialExpProjection
open NLAPolynomialExpState NLAPolynomialExpPrimitiveCalls NLAPolynomialExpLayout

theorem initial_layout_execution (k d M N source output B : ℕ) (g : Polynomial ℂ)
    (hg : g.degree<(M:WithBot ℕ)) (hMP : M≤2^d) (hBefore : source+2*M≤B)
    (s : MachineState) (hpc : s.pc=address k 3) (hData : InputData M N source output B s)
    (hDepth : s.indices 100=d) (hCapacity : s.indices 103=2^d)
    (hWords : ∀ i<M, readComplex s.memory source i=g.coeff i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 5 ∧
      ticks≤19*(2^d)+49 ∧ InputData M N source output B final ∧ RoundData k d B final ∧
      final.indices 5019=0 ∧ (∀ i<2^d, readComplex final.memory B i=g.coeff i) ∧
      (∀ z, z<B ∨ B+2*(2^d)≤z → final.memory z=s.memory z) ∧
      (∀ r, 5050≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  let P := 2^d
  let args := prepared k 3 4 (layoutAssignments k) s
  have heArgs : execute (rootProgram k) 21 s=some args :=
    setup_execution k 3 4 (layoutAssignments k) (by decide) rfl s hpc
  have hmArgs : args.memory=s.memory := setup_memory k 3 4 (layoutAssignments k) s
  have hiArgs (r : ℕ) (hLo : 5000≤r) (hHi : r≤5004) : args.indices r=s.indices r := by
    apply setup_index
    simp [layoutAssignments,NLANaturalIndexCode.destination]
    omega
  have hInputArgs : InputData M N source output B args := InputData.transfer M N source output B s args hData hiArgs
  have hv := layout_values k {s with pc := 0}
  simp only [hDepth,hCapacity,hData.workspace,hData.sourceCount,hData.sourcePointer] at hv
  obtain ⟨hP,hK,hTwice,hF,hL,hR,hWork,hEnd,hCounter,hOne,hCount,hPrefix,hSource,hOutput⟩ := hv
  have hRoundArgs : RoundData k d B args := ⟨hP,hK,hTwice,hF,hL,hR,hWork,hEnd,hOne⟩
  obtain ⟨tp,final,hePad,hpcFinal,htPad,hCountFinal,hwPad,hmPad,hiPad,hrPad⟩ :=
    pad_execution k 4 5 P M source B (by decide) rfl g hMP (Or.inr hBefore) args
      (prepared_pc k 3 4 (layoutAssignments k) s) hCount hPrefix hSource hOutput
      (by simpa only [hmArgs] using hWords)
  have hInputFinal : InputData M N source output B final := InputData.transfer M N source output B args final hInputArgs
    (by intro r hLo hHi;exact hiPad r (by omega))
  have hRoundFinal : RoundData k d B final := RoundData.transfer k d B args final hRoundArgs
    (by intro r hLo hHi hNe;exact hiPad r (by omega))
  refine ⟨21+tp,final,?_,hpcFinal,by omega,hInputFinal,hRoundFinal,
    (hiPad 5019 (by decide)).trans hCounter,?_,?_,?_,?_⟩
  · rw [execute_add,heArgs,Option.bind_some,hePad]
  · simpa only [truncate_eq_self M g hg] using hwPad
  · intro z hz;exact (hmPad z hz).trans (congrFun hmArgs z)
  · intro r hr;exact (hiPad r (by omega)).trans
      (setup_high_frame k 3 4 (layoutAssignments k) s (by simp) r hr)
  · intro r hr;exact (hrPad r (by omega)).trans (congrFun (setup_registers k 3 4 (layoutAssignments k) s) r)

end NLAPolynomialExpInitialLayout
