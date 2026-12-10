module

/- One fixed complete ordinary-input finite logarithm program. It computes
   its capacity, reciprocal, derivative/product buffers and every output word. -/
public import SpectralRegularisation.Implementation.PolynomialLogFinishWork

@[expose] public section

noncomputable section
namespace NLAPolynomialLogExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
open NLAPolynomialLogProgram NLAPolynomialLogLayout
open scoped PowerSeries

def logClock (k M N : ℕ) : ℕ :=
  let P := NLATruncatedReciprocalMachine.workCapacity M N
  let K := Nat.clog 2 (max M N)
  K*(2*NLAToomRootExecution.rootClock k P+48*P+102)+NLAToomRootExecution.rootClock k P+
    70*P+14*N+3*K+224

theorem rootProgram_correct (k M N source output B : ℕ) (hk : 2≤k) (hN : 0<N)
    (hSourceBefore : source+2*M≤B) (hOutputBefore : output+2*N≤B)
    (hSeparate : source+2*M≤output ∨ output+2*N≤source)
    (f : Polynomial ℂ) (hf : f.degree<(M:WithBot ℕ)) (hf0 : f.coeff 0=1)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 0=M) (hTarget : s.indices 1=N)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) (hB : s.indices 17=B)
    (hWords : ∀ i<M, readComplex s.memory source i=f.coeff i) :
    let P := NLATruncatedReciprocalMachine.workCapacity M N
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ Halted (rootProgram k) final ∧
      final.pc=address k 10 ∧ ticks ≤ logClock k M N ∧
      final.indices 0=N ∧ final.indices 16=output ∧ final.indices 4510=P ∧
      M≤P ∧ N≤P ∧ 0<P ∧ P<2*max 1 (max M N) ∧
      (∀ i<N, readComplex final.memory output i=(PowerSeries.trunc N (PowerSeries.logOf (f : ℂ⟦X⟧))).coeff i) ∧
      (∀ i<M, readComplex final.memory source i=f.coeff i) ∧
      (∀ z, (z<output ∨ output+2*N≤z) → (z<B ∨ workspaceEnd k P B≤z) → final.memory z=s.memory z) ∧
      (∀ r, 4530≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  let P := NLATruncatedReciprocalMachine.workCapacity M N
  obtain ⟨tp,operands,hePrefix,hpcPrefix,htPrefix,hData,hMP,hNP,hPositive,hUpper,hDerivativeDegree,hDerivative,hInverse,hmPrefix,hiPrefix,hrPrefix⟩ :=
    NLAPolynomialLogPadPrefix.prefix_execution k M N source output B hk hSourceBefore f hf hf0
      s hpc hM hTarget hSource hOutput hB hWords
  obtain ⟨tf,final,heFinish,hpcFinal,htFinish,hCount,hOutputFinal,hDataFinal,hCoeffs,hmFinish,hiFinish,hrFinish⟩ :=
    NLAPolynomialLogFinish.finish_execution k M N source output B hk hN hOutputBefore f hf0
      operands hpcPrefix hData hNP hPositive hDerivativeDegree hDerivative hInverse
  have hFrame : ∀ z, (z<output ∨ output+2*N≤z) → (z<B ∨ workspaceEnd k P B≤z) → final.memory z=s.memory z := by
    intro z hOut hWork
    have hQEnd : productBase k P B≤workspaceEnd k P B := by dsimp [workspaceEnd];omega
    have hPrefixOutside : z<B ∨ productBase k P B≤z := hWork.elim Or.inl (fun h => Or.inr (hQEnd.trans h))
    exact (hmFinish z hOut hWork).trans (hmPrefix z hPrefixOutside)
  have hInput : ∀ i<M, readComplex final.memory source i=f.coeff i := by
    intro i hi
    have hReOutside : source+2*i<output ∨ output+2*N≤source+2*i := by
      rcases hSeparate with h|h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hImOutside : source+2*i+1<output ∨ output+2*N≤source+2*i+1 := by
      rcases hSeparate with h|h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hRe := hFrame (source+2*i) hReOutside (Or.inl (by omega))
    have hIm := hFrame (source+2*i+1) hImOutside (Or.inl (by omega))
    exact (NLAPolynomialPadCopy.readComplex_congr source i hRe hIm).trans (hWords i hi)
  have hClock : tp+tf≤logClock k M N := by dsimp [logClock];omega
  refine ⟨tp+tf,final,?_,root_halted k final hpcFinal,hpcFinal,hClock,hCount,hOutputFinal,hDataFinal.capacity,
    hMP,hNP,hPositive,hUpper,hCoeffs,hInput,hFrame,?_,?_⟩
  · rw [execute_add,hePrefix,Option.bind_some,heFinish]
  · intro r hr
    exact (hiFinish r hr).trans (hiPrefix r hr)
  · intro r hr
    exact (hrFinish r hr).trans (hrPrefix r hr)

theorem rootProgram_in_caller (before after : Program) (stop : Instruction)
    (k M N source output B : ℕ) (hk : 2≤k) (hN : 0<N)
    (hSourceBefore : source+2*M≤B) (hOutputBefore : output+2*N≤B)
    (hSeparate : source+2*M≤output ∨ output+2*N≤source)
    (f : Polynomial ℂ) (hf : f.degree<(M:WithBot ℕ)) (hf0 : f.coeff 0=1)
    (s : MachineState) (hpc : s.pc=before.length) (hM : s.indices 0=M) (hTarget : s.indices 1=N)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) (hB : s.indices 17=B)
    (hWords : ∀ i<M, readComplex s.memory source i=f.coeff i) :
    let P := NLATruncatedReciprocalMachine.workCapacity M N
    ∃ ticks final, execute (embedProgram before (rootProgram k) after stop) ticks s=some final ∧
      (embedProgram before (rootProgram k) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address k 10 ∧ ticks ≤ logClock k M N ∧
      final.indices 0=N ∧ final.indices 16=output ∧ final.indices 4510=P ∧
      M≤P ∧ N≤P ∧ 0<P ∧ P<2*max 1 (max M N) ∧
      (∀ i<N, readComplex final.memory output i=(PowerSeries.trunc N (PowerSeries.logOf (f : ℂ⟦X⟧))).coeff i) ∧
      (∀ i<M, readComplex final.memory source i=f.coeff i) ∧
      (∀ z, (z<output ∨ output+2*N≤z) → (z<B ∨ workspaceEnd k P B≤z) → final.memory z=s.memory z) ∧
      (∀ r, 4530≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨ticks,result,he,hh,hp,ht,hCount,hOut,hCapacity,hMP,hNP,hPositive,hUpper,hw,hInput,hm,hi,hr⟩ :=
    rootProgram_correct k M N source output B hk hN hSourceBefore hOutputBefore hSeparate f hf hf0 initial rfl
      hM hTarget hSource hOutput hB hWords
  have hStart : relocateState before.length initial=s := by
    change {s with pc := before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before (rootProgram k) after stop ticks initial result he
  rw [hStart] at hTrace
  exact ⟨ticks,relocateState before.length result,hTrace,embedProgram_halt_target before (rootProgram k) after stop result hh,
    congrArg (before.length+·) hp,ht,hCount,hOut,hCapacity,hMP,hNP,hPositive,hUpper,hw,hInput,hm,hi,hr⟩

end NLAPolynomialLogExecution
