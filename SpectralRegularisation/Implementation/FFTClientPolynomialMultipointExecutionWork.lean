module

/- Attributed source port of PolynomialMultipointExecutionWork; original pinned source SHA256 b8792b7f4ec16b44ed7c04723652410bb969c750ef98e6400e87e2fc41e2bb20. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMultipointLoopWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialMultipointExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientPolynomialMultipointProgram
  NLAFFTClientPolynomialMultipointLayout NLAFFTClientPolynomialMultipointInvariant NLAFFTClientPolynomialMultipointPrefix
  NLAFFTClientPolynomialMultipointLoop NLAPolynomialProductTreeLayout NLAPolynomialProductTreeAlgebra
  NLAPolynomialRemainderTreeAlgebra

def multipointClock (k N m : ℕ) : ℕ :=
  NLAFFTClientPolynomialProductTreeRootExecution.treeClock k m+
  NLAFFTClientPolynomialRemainderUniformClock.uniformDivisionClock k (globalSize N (2^Nat.clog 2 m))+
  19*(2^Nat.clog 2 m)+97+loopClock k (Nat.clog 2 m) 0 (Nat.clog 2 m)

theorem multipointProgram_correct (k N m psrc source B : ℕ) (hk : 32 ≤ k) (p : Polynomial ℂ) (points : ℕ → ℂ)
    (hp : p.degree < (N : WithBot ℕ)) (hPBefore : psrc+2*N ≤ B) (hBefore : source+2*m ≤ B)
    (s : MachineState) (hpc : s.pc = 0) (hN : s.indices 0 = N) (hM : s.indices 1 = m)
    (hP : s.indices 15 = psrc) (hSource : s.indices 16 = source) (hB : s.indices 17 = B)
    (hPWords : ∀ i < N, readComplex s.memory psrc i = p.coeff i)
    (hWords : ∀ i < m, readComplex s.memory source i = points i) :
    ∃ steps final, execute (rootProgram k) steps s = some final ∧ Halted (rootProgram k) final ∧
      final.pc = address k 12 ∧ steps ≤ multipointClock k N m ∧ m ≤ final.indices 2605 ∧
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
  obtain ⟨tp,ready,hePrefix,hpcReady,htPrefix,hCapacity,hReady⟩ :=
    prefix_execution k N m psrc source B hk p points hp hPBefore hBefore s hpc hN hM hP hSource hB hPWords hWords
  obtain ⟨tl,final,heLoop,hh,hpcFinal,htLoop,hFinal⟩ :=
    loop_execution s k N m (Nat.clog 2 m) B (Nat.clog 2 m) 0 p points hk (by omega) ready hpcReady hReady
  have hTrace : execute (rootProgram k) (tp+tl) s = some final := by
    rw [execute_add,hePrefix,Option.bind_some,heLoop]
  have hLow : ∀ x, x < B → final.memory x = s.memory x := fun x hx => hFinal.memory x (Or.inl hx)
  refine ⟨tp+tl,final,hTrace,hh,hpcFinal,by unfold multipointClock;omega,
    by rw [hFinal.fixed.leaves];exact hCapacity,hFinal.fixed.leaves,hFinal.fixed.depth,hFinal.nodes,
    by simpa only [width_last] using hFinal.currentWidth,hFinal.remainderCursor,?_,?_,?_,
    hFinal.memory,hFinal.indices,hFinal.registers⟩
  · intro i hi
    rw [hFinal.remainderCursor]
    have h := hFinal.remainders i (hi.trans_le hCapacity) 0 (by simp [width_last])
    simpa [width_last,readComplex,Nat.mul_comm,
      nodeRemainder_leaf_value p m points i hi] using h
  · intro i hi
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory final.memory psrc N B hLow hPBefore i hi).trans
      (hPWords i hi)
  · intro i hi
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory final.memory source m B hLow hBefore i hi).trans
      (hWords i hi)

end NLAFFTClientPolynomialMultipointExecution
