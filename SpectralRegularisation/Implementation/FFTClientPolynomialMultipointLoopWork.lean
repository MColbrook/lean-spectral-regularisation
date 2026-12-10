module

/- Attributed source port of PolynomialMultipointLoopWork; original pinned source SHA256 ad62568e3b3ca08e0b32d2efcd3388d01e5d7a97cc13725a657be2291d11e5c7. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMultipointBodyWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialMultipointLoop
open DeterministicSpectralRegularisation NLAFFTClientPolynomialMultipointProgram
  NLAFFTClientPolynomialMultipointInvariant NLAFFTClientPolynomialMultipointBody


theorem loop_execution (initial : MachineState) (k N m K B remaining a : ℕ) (p : Polynomial ℂ) (points : ℕ → ℂ)
    (hk : 32 ≤ k) (hCount : a+remaining = K) (s : MachineState)
    (hpc : s.pc = address k 5) (hInv : MultipointInvariant initial k N m K B p points a s) :
    ∃ steps final, execute (rootProgram k) steps s = some final ∧ Halted (rootProgram k) final ∧
      final.pc = address k 12 ∧ steps ≤ loopClock k K a remaining ∧
      MultipointInvariant initial k N m K B p points K final := by
  induction remaining generalizing a s with
  | zero =>
    have ha : a = K := by omega
    subst a
    let final : MachineState := {s with pc := address k 12}
    have he : execute (rootProgram k) 1 s = some final := by
      simp [execute,step,hpc,guard_fetch,hInv.counter,hInv.limit,final]
    exact ⟨1,final,he,root_halted k final rfl,rfl,le_rfl,
      invariant_at_pc initial s k N m K B K (address k 12) p points hInv⟩
  | succ remaining ih =>
    have ha : a < K := by omega
    have heGuard : execute (rootProgram k) 1 s = some {s with pc := address k 6} := by
      simp [execute,step,hpc,guard_fetch,hInv.counter,hInv.limit,ha]
    obtain ⟨tb,atIncrement,heBody,htBody,hFetch,hCounter,hLimit,hOne,hNext⟩ :=
      body_execution initial s k N m K B a hk p points hInv ha
    have heIncrement : execute (rootProgram k) 1 atIncrement =
        some (countedLoopBump atIncrement 2630 2632 (address k 5)) := by
      simp [execute,step,hFetch,countedLoopBump]
    obtain ⟨t,final,he,hhFinal,hpcFinal,ht,hFinal⟩ := ih (a+1) (by omega)
      (countedLoopBump atIncrement 2630 2632 (address k 5)) rfl hNext
    have hTrace : execute (rootProgram k) (1+tb+1+t) s = some final := by
      rw [execute_add,execute_add,execute_add,heGuard,Option.bind_some,heBody,
        Option.bind_some,heIncrement,Option.bind_some,he]
    refine ⟨1+tb+1+t,final,hTrace,hhFinal,hpcFinal,?_,hFinal⟩
    simp only [loopClock]
    omega

end NLAFFTClientPolynomialMultipointLoop
