module

/- Attributed source port of PolynomialArrayInterpolationLoopWork; original pinned source SHA256 0b169b3e28e424e919441170ab68fec44cde73a5b17d7f0d097646f8b8ab700b. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayInterpolationBodyWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialArrayInterpolationLoop
open DeterministicSpectralRegularisation
open NLAFFTClientPolynomialArrayInterpolationProgram NLAFFTClientPolynomialArrayInterpolationData
open NLAFFTClientPolynomialArrayInterpolationInvariant NLAFFTClientPolynomialArrayInterpolationBody

theorem loop_execute (k E L source output : ℕ) (hk : 32 ≤ k)
    (initial s : MachineState) (hBefore : valuesEnd source E L ≤ output)
    (hpc : s.pc=address k 1) (hInv : Invariant k E L source output initial 0 s) :
    ∃ ticks t, execute (arrayProgram k) ticks s=some t ∧ t.pc=address k 9 ∧
      Invariant k E L source output initial E t ∧
      ticks ≤ E*(NLAFFTClientPolynomialInterpolationExecution.interpolationClock k L+30*L+45)+1 := by
  let Inv := Invariant k E L source output initial
  have hBody : ∀ (row : ℕ) (u : MachineState), row<E → u.pc=address k 1 →
      u.indices 9707=row → u.indices 9700=E → u.indices 9711=1 → Inv row u →
      ∃ (ticks : ℕ) (v : MachineState),
        execute (arrayProgram k) ticks {u with pc:=address k 2}=some v ∧
        ticks ≤ NLAFFTClientPolynomialInterpolationExecution.interpolationClock k L+30*L+43 ∧
        (arrayProgram k)[v.pc]?=some (.indexAdd 9707 9707 9711 (address k 1)) ∧
        v.indices 9707=row ∧ v.indices 9700=E ∧ v.indices 9711=1 ∧
        Inv (row+1) (countedLoopBump v 9707 9711 (address k 1)) := by
    intro row u hr hpc hrow hE h1 hI
    exact body_execute k E L source output row hk initial {u with pc:=address k 2}
      hBefore hr rfl (invariant_pc k E L source output row (address k 2) initial u hI)
  obtain ⟨ticks,t,he,hpcFinal,hrowFinal,hEFinal,h1Final,hIFinal,ht⟩ :=
    countedLoop_execution_at (arrayProgram k) 9707 9700 9711 (address k 1) (address k 2)
      (address k 9) E (NLAFFTClientPolynomialInterpolationExecution.interpolationClock k L+30*L+43)
      (by decide) (by decide) (guard_instruction k) Inv hBody E 0 s (by omega)
      hpc hInv.cached.counter hInv.cached.entries hInv.cached.one hInv
  have hI : Invariant k E L source output initial E t := by
    rcases hIFinal with ⟨hc,hco,hm,hi,hr⟩
    rcases hc with ⟨he,hl,ht,hn,ha,hj,hs,ho,h0,h1,h2,hst⟩
    exact ⟨⟨he,hl,ht,hn,ha,hj,hs,ho,h0,h1,h2,hst⟩,hco,hm,hi,hr⟩
  exact ⟨ticks,t,he,hpcFinal,hI,by simpa only [Nat.add_assoc] using ht⟩

/-- Ordinary point-major value words to entry-major polynomial coefficients.
Every gather, generated integer-node interpolation, copy and loop step executes. -/
theorem arrayProgram_correct (k E L source output : ℕ) (hk : 32 ≤ k)
    (s : MachineState) (hBefore : valuesEnd source E L ≤ output)
    (hpc : s.pc=0) (hE : s.indices 0=E) (hL : s.indices 1=L)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) :
    ∃ ticks t, execute (arrayProgram k) ticks s=some t ∧ Halted (arrayProgram k) t ∧
      ticks ≤ E*(NLAFFTClientPolynomialInterpolationExecution.interpolationClock k L+30*L+45)+19 ∧
      Completed t.memory s.memory source output E E L ∧
      (∀ z, z<output → t.memory z=s.memory z) ∧
      (∀ z, (z<output ∨ valuesEnd output E L ≤ z) →
        (z<temporaryValues output E L ∨ endAddress k output E L ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 9760 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  have hStart : s.pc=address k 0 := by simpa [address] using hpc
  obtain ⟨ready,hSetup,hpcReady,hInv⟩ :=
    setup_invariant k E L source output s hStart hE hL hSource hOutput
  obtain ⟨tl,t,hLoop,hpcFinal,hIFinal,ht⟩ :=
    loop_execute k E L source output hk s ready hBefore hpcReady hInv
  have hExec : execute (arrayProgram k) (18+tl) s=some t := by
    rw [execute_add,hSetup,Option.bind_some]
    exact hLoop
  refine ⟨18+tl,t,hExec,program_halted k t hpcFinal,by omega,hIFinal.coefficients,?_,
    hIFinal.memoryFrame,hIFinal.indexFrame,hIFinal.realFrame⟩
  intro z hz
  apply hIFinal.memoryFrame z (Or.inl hz) (Or.inl ?_)
  dsimp only [temporaryValues,valuesEnd]
  omega

end NLAFFTClientPolynomialArrayInterpolationLoop
