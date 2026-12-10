module

/- Attributed source port of PolynomialArrayEvaluationLoopWork; original pinned source SHA256 1a503499982b7de2f6214917c18e8acb3eab783f4c0c8d98eec6f7f3e381ff39. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayEvaluationBodyWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialArrayEvaluationLoop
open DeterministicSpectralRegularisation
open NLAFFTClientPolynomialArrayEvaluationProgram NLAFFTClientPolynomialArrayEvaluationData
open NLAFFTClientPolynomialArrayEvaluationInvariant NLAFFTClientPolynomialArrayEvaluationBody

theorem loop_execute (k E N m cb ob nb B : ℕ) (hk : 32 ≤ k)
    (p : ℕ → Polynomial ℂ) (initial s : MachineState)
    (hInputs : Inputs E N m cb ob nb B p initial)
    (hpc : s.pc=address k 1) (hInv : Invariant k E N m cb ob nb B p initial 0 s) :
    ∃ ticks t, execute (arrayProgram k) ticks s=some t ∧ t.pc=address k 7 ∧
      Invariant k E N m cb ob nb B p initial E t ∧
      ticks ≤ E*(NLAFFTClientPolynomialMultipointExecution.multipointClock k N m+19*m+34)+1 := by
  let Inv := Invariant k E N m cb ob nb B p initial
  have hBody : ∀ (j : ℕ) (u : MachineState), j<E → u.pc=address k 1 →
      u.indices 7007=j → u.indices 7000=E → u.indices 7010=1 → Inv j u →
      ∃ (ticks : ℕ) (v : MachineState),
        execute (arrayProgram k) ticks {u with pc:=address k 2}=some v ∧
        ticks ≤ NLAFFTClientPolynomialMultipointExecution.multipointClock k N m+19*m+32 ∧
        (arrayProgram k)[v.pc]?=some (.indexAdd 7007 7007 7010 (address k 1)) ∧
        v.indices 7007=j ∧ v.indices 7000=E ∧ v.indices 7010=1 ∧
        Inv (j+1) (countedLoopBump v 7007 7010 (address k 1)) := by
    intro j u hj hpc hjReg hEReg h1Reg hI
    exact body_execute k E N m cb ob nb B j hk p initial {u with pc:=address k 2}
      hInputs hj rfl (invariant_pc k E N m cb ob nb B p initial u j (address k 2) hI)
  obtain ⟨ticks,t,he,hpcFinal,hjFinal,hEFinal,h1Final,hIFinal,ht⟩ :=
    countedLoop_execution_at (arrayProgram k) 7007 7000 7010 (address k 1) (address k 2)
      (address k 7) E (NLAFFTClientPolynomialMultipointExecution.multipointClock k N m+19*m+32)
      (by decide) (by decide) (guard_instruction k) Inv hBody E 0 s (by omega)
      hpc hInv.cached.row hInv.cached.entries hInv.cached.one hInv
  have hI : Invariant k E N m cb ob nb B p initial E t := by
    rcases hIFinal with ⟨hc,hco,hv,hm,hi,hr⟩
    rcases hc with ⟨he,hn,hc,hcp,hop,hnb,hb,hj,hz,h1,hcn,hom⟩
    exact ⟨⟨he,hn,hc,hcp,hop,hnb,hb,hj,hz,h1,hcn,hom⟩,hco,hv,hm,hi,hr⟩
  exact ⟨ticks,t,he,hpcFinal,hI,by simpa only [Nat.add_assoc] using ht⟩

/-- Ordinary coefficient rows to ordinary integer-node evaluation rows.
All row calls, generated nodes, copy-out operations and control are executed. -/
theorem arrayProgram_correct (k E N m cb ob nb B : ℕ) (hk : 32 ≤ k)
    (p : ℕ → Polynomial ℂ) (s : MachineState) (hInputs : Inputs E N m cb ob nb B p s)
    (hpc : s.pc=0) (hE : s.indices 0=E) (hN : s.indices 1=N)
    (hm : s.indices 2=m) (hcb : s.indices 15=cb) (hob : s.indices 16=ob)
    (hnb : s.indices 18=nb) (hB : s.indices 17=B) :
    ∃ ticks t, execute (arrayProgram k) ticks s=some t ∧ Halted (arrayProgram k) t ∧
      ticks ≤ E*(NLAFFTClientPolynomialMultipointExecution.multipointClock k N m+19*m+34)+14 ∧
      Values t.memory ob E m p ∧ Coefficients t.memory cb E N p ∧
      (∀ z, (z<ob ∨ ob+2*E*m ≤ z) → (z<nb ∨ nb+2*m ≤ z) →
        (z<B ∨ NLAFFTClientIntegerNodeMultipoint.endAddress k N m B ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 7020 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  have hStart : s.pc=address k 0 := by simpa [address] using hpc
  obtain ⟨ready,hSetup,hpcReady,hInv⟩ :=
    setup_invariant k E N m cb ob nb B p s hInputs hStart hE hN hm hcb hob hnb hB
  obtain ⟨tl,t,hLoop,hpcFinal,hIFinal,ht⟩ :=
    loop_execute k E N m cb ob nb B hk p s ready hInputs hpcReady hInv
  have hExec : execute (arrayProgram k) (13+tl) s=some t := by
    rw [execute_add,hSetup,Option.bind_some]
    exact hLoop
  exact ⟨13+tl,t,hExec,program_halted k t hpcFinal,by omega,
    hIFinal.values,hIFinal.coefficients,hIFinal.memoryFrame,hIFinal.indexFrame,hIFinal.realFrame⟩

end NLAFFTClientPolynomialArrayEvaluationLoop
