module

/- Attributed source port of PolynomialMultipointWork; original pinned source SHA256 a165c0f11650ebdc3e400d1ed0c0782d0958d1c58b31aeb985e02141eccdb394. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMultipointExecutionWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialMultipoint
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientPolynomialMultipointProgram
  NLAFFTClientPolynomialMultipointLayout NLAFFTClientPolynomialMultipointExecution

theorem multipointProgram_in_caller (before after : Program) (stop : Instruction)
    (k N m psrc source B : ℕ) (hk : 32 ≤ k) (p : Polynomial ℂ) (points : ℕ → ℂ)
    (hp : p.degree < (N : WithBot ℕ)) (hPBefore : psrc+2*N ≤ B) (hBefore : source+2*m ≤ B)
    (s : MachineState) (hpc : s.pc = before.length) (hN : s.indices 0 = N) (hM : s.indices 1 = m)
    (hP : s.indices 15 = psrc) (hSource : s.indices 16 = source) (hB : s.indices 17 = B)
    (hPWords : ∀ i < N, readComplex s.memory psrc i = p.coeff i)
    (hWords : ∀ i < m, readComplex s.memory source i = points i) :
    ∃ steps final, execute (embedProgram before (rootProgram k) after stop) steps s = some final ∧
      (embedProgram before (rootProgram k) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+address k 12 ∧ steps ≤ multipointClock k N m ∧ m ≤ final.indices 2605 ∧
      final.indices 2605 = 2^Nat.clog 2 m ∧ final.indices 2606 = Nat.clog 2 m ∧
      final.indices 2634 = 2^Nat.clog 2 m ∧ final.indices 2633 = 1 ∧
      final.indices 2636 = remainderBase (treeEnd B (67*k+4) (Nat.clog 2 m)) (2^Nat.clog 2 m) (Nat.clog 2 m) ∧
      (∀ i < m, readComplex final.memory (final.indices 2636) i = p.eval (points i)) ∧
      (∀ i < N, readComplex final.memory psrc i = p.coeff i) ∧
      (∀ i < m, readComplex final.memory source i = points i) ∧
      (∀ x, x < B ∨ workspaceEnd k
        (workspace (treeEnd B (67*k+4) (Nat.clog 2 m)) (2^Nat.clog 2 m) (Nat.clog 2 m)) N (2^Nat.clog 2 m) ≤ x →
        final.memory x = s.memory x) ∧
      (∀ r, 2700 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t,result,he,hh,hpFinal,ht,hSize,hL,hK,hCount,hWidth,hOutput,hValues,hCoeffs,hPoints,hm,hi,hr⟩ :=
    multipointProgram_correct k N m psrc source B hk p points hp hPBefore hBefore initial rfl hN hM hP hSource hB hPWords hWords
  have hStart : relocateState before.length initial = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before (rootProgram k) after stop t initial result he
  rw [hStart] at hTrace
  exact ⟨t,relocateState before.length result,hTrace,
    embedProgram_halt_target before (rootProgram k) after stop result hh,
    by change before.length+result.pc = _;rw [hpFinal],ht,hSize,hL,hK,hCount,hWidth,hOutput,
    hValues,hCoeffs,hPoints,hm,hi,hr⟩

theorem paddedCount_upper (m : ℕ) : 2^Nat.clog 2 m < 2*max 1 m := by
  simpa only [NLAFixedArityToom.paddedCount,NLAFixedArityToom.paddingLevel] using
    NLAFixedArityToom.paddedCount_lt_radix_mul 2 m (by decide)

end NLAFFTClientPolynomialMultipoint
