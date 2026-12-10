module

/- Complete ordinary-input exponential prefix. Capacity, all logarithms,
   corrections, products and every Newton iteration are actual execution. -/
public import SpectralRegularisation.Implementation.PolynomialExpInitialWork
public import SpectralRegularisation.Implementation.PolynomialExpLoopWork
public import SpectralRegularisation.Implementation.PolynomialExpOutputWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
namespace NLAPolynomialExpExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial NLANewtonReciprocal
open NLAPolynomialExpProgram NLAPolynomialExpLayout NLAPolynomialExpState NLAPolynomialExpRound
open NLAPolynomialExpInitial NLAPolynomialExpLoop NLAPolynomialExpOutput NLAFixedCapacityNewtonExp

def expClock (k M N : ℕ) : ℕ :=
  let d := Nat.clog 2 (max M N)
  d*roundClock k d+3*d+27*(2^d)+19*N+122

theorem add_clock_bound (ti tl tout d P N T : ℕ)
    (hi : ti≤3*d+27*P+83) (hl : tl≤d*T+1) (ho : tout≤19*N+38) :
    ti+(tl+tout)≤d*T+3*d+27*P+19*N+122 := by omega

theorem rootProgram_correct (k M N source output B : ℕ) (hk : 2≤k)
    (hSourceBefore : source+2*M≤B) (hOutputBefore : output+2*N≤B)
    (hSeparate : source+2*M≤output ∨ output+2*N≤source)
    (g : Polynomial ℂ) (hg : g.degree<(M:WithBot ℕ)) (hg0 : g.coeff 0=0)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 0=M) (hN : s.indices 1=N)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) (hB : s.indices 17=B)
    (hWords : ∀ i<M, readComplex s.memory source i=g.coeff i) :
    let d := Nat.clog 2 (max M N)
    let P := 2^d
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ Halted (rootProgram k) final ∧
      final.pc=address k 27 ∧ ticks≤expClock k M N ∧ final.indices 0=N ∧ final.indices 16=output ∧
      final.indices 5010=P ∧ final.indices 5018=workspaceEnd k P B ∧
      M≤P ∧ N≤P ∧ 0<P ∧ P<2*max 1 (max M N) ∧
      (∀ i<N, readComplex final.memory output i=(PowerSeries.trunc N (NLAFormalLogExp.expOf (g : PowerSeries ℂ))).coeff i) ∧
      (∀ i<M, readComplex final.memory source i=g.coeff i) ∧
      (∀ z, (z<output ∨ output+2*N≤z) → (z<B ∨ workspaceEnd k P B≤z) → final.memory z=s.memory z) ∧
      (∀ r, 5050≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  let d := Nat.clog 2 (max M N)
  let P := 2^d
  have hInitEnd : B+4*P≤workspaceEnd k P B := by
    dsimp [workspaceEnd]
    have hMul := Nat.mul_le_mul_right P (show 4≤201*k+28 by omega)
    omega
  have hBF : B≤currentBase P B := by dsimp [currentBase];omega
  obtain ⟨ti,initialized,heInitial,hpcInitial,htInitial,hInputInitial,hRoundInitial,hCounterInitial,hMP,hNP,hP,hUpper,hG,hF,hmInitial,hiInitial,hrInitial⟩ :=
    initial_execution k M N source output B g hg hSourceBefore s hpc hM hN hSource hOutput hB hWords
  have hgP : g.degree<(P:WithBot ℕ) := hg.trans_le (by exact_mod_cast hMP)
  obtain ⟨tl,iterated,heLoop,hpcLoop,htLoop,hCounterLoop,hwLoop,hmLoop,hiLoop,hiLoopHigh,hrLoop⟩ :=
    loop_from_stage k d B d 0 hk (by omega) g hgP hg0 initialized hpcInitial hRoundInitial
      hInputInitial.workspace hCounterInitial hG (by simpa only [fixedApprox] using hF)
  have hInputLoop : InputData M N source output B iterated := InputData.transfer M N source output B initialized iterated hInputInitial
    (by intro r hLo hHi;exact hiLoop r hLo (by omega) (by omega))
  have hRoundLoop : RoundData k d B iterated := RoundData.transfer k d B initialized iterated hRoundInitial
    (by intro r hLo hHi hNe;exact hiLoop r (by omega) hHi hNe)
  obtain ⟨tout,final,heOutput,hpcFinal,htOutput,hCountFinal,hOutputFinal,hwOutput,hmOutput,hiOutput,hiOutputHigh,hrOutput⟩ :=
    output_execution k d M N source output B (fixedApprox g d d) hOutputBefore hNP iterated hpcLoop hInputLoop hRoundLoop hwLoop
  have hFrame : ∀ z, (z<output ∨ output+2*N≤z) → (z<B ∨ workspaceEnd k P B≤z) → final.memory z=s.memory z := by
    intro z hOut hWork
    have hLoopOutside : z<currentBase P B ∨ workspaceEnd k P B≤z :=
      hWork.elim (fun h => Or.inl (h.trans_le hBF)) Or.inr
    have hInitialOutside : z<B ∨ B+4*P≤z := hWork.elim Or.inl (fun h => Or.inr (hInitEnd.trans h))
    exact (hmOutput z hOut).trans ((hmLoop z hLoopOutside).trans (hmInitial z hInitialOutside))
  have hInputWords : ∀ i<M, readComplex final.memory source i=g.coeff i := by
    intro i hi
    have hEvenOut : source+2*i<output ∨ output+2*N≤source+2*i := by
      rcases hSeparate with h|h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hOddOut : source+2*i+1<output ∨ output+2*N≤source+2*i+1 := by
      rcases hSeparate with h|h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    exact (NLAPolynomialPadCopy.readComplex_congr source i
      (hFrame _ hEvenOut (Or.inl (by omega))) (hFrame _ hOddOut (Or.inl (by omega)))).trans (hWords i hi)
  have hCapacityFinal : final.indices 5010=P := (hiOutput 5010 (by decide) (by decide)).trans hRoundLoop.capacity
  have hEndFinal : final.indices 5018=workspaceEnd k P B := (hiOutput 5018 (by decide) (by decide)).trans hRoundLoop.endPointer
  refine ⟨ti+(tl+tout),final,?_,root_halted k final hpcFinal,hpcFinal,?_,hCountFinal,hOutputFinal,
    hCapacityFinal,hEndFinal,hMP,hNP,hP,hUpper,?_,hInputWords,hFrame,?_,?_⟩
  · rw [execute_add,heInitial,Option.bind_some,execute_add,heLoop,Option.bind_some,heOutput]
  · change ti+(tl+tout)≤d*roundClock k d+3*d+27*P+19*N+122
    exact add_clock_bound ti tl tout d P N (roundClock k d) htInitial htLoop htOutput
  · intro i hi
    have hCoefficient : (fixedApprox g d d).coeff i=
        (PowerSeries.trunc N (NLAFormalLogExp.expOf (g : PowerSeries ℂ))).coeff i := by
      rw [fixedApprox_eq_exponential_prefix g hg0 d,PowerSeries.coeff_trunc,PowerSeries.coeff_trunc,
        ite_eq_left (hi.trans_le hNP),ite_eq_left hi]
    exact (hwOutput i hi).trans ((truncate_coeff_below N (fixedApprox g d d) i hi).trans hCoefficient)
  · intro r hr;exact (hiOutputHigh r hr).trans ((hiLoopHigh r hr).trans (hiInitial r hr))
  · intro r hr;exact (hrOutput r hr).trans ((hrLoop r hr).trans (hrInitial r hr))

end NLAPolynomialExpExecution
