module

/- Attributed source port of PolynomialWeightedTreeLoopWork; original pinned source SHA256 4259f1838aea4605483c3689c9775cee954bede7c831ebe2e1b750fb371891c3. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialWeightedTreePrefixWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialWeightedTreeBodyWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialWeightedTreeLoop
open DeterministicSpectralRegularisation NLAFFTClientPolynomialWeightedTreeProgram
open NLAFFTClientPolynomialWeightedTreeInvariant NLAFFTClientPolynomialWeightedTreeBody

def loopClock (k K : ℕ) : ℕ→ℕ→ℕ
  | _,0 => 1
  | h,r+1 => bodyClock k K h+2+loopClock k K (h+1) r

theorem invariant_at_pc (initial s : MachineState) (k m K source weightsSource B h pc : ℕ)
    (points weights : ℕ→ℂ) (hInv : TreeInvariant initial k m K source weightsSource B points weights h s) :
    TreeInvariant initial k m K source weightsSource B points weights h {s with pc := pc} := by
  exact {
    fixed := FixedData.transfer k m K source weightsSource B s _ hInv.fixed (by intro r hr;rfl)
    level := hInv.level
    nodes := hInv.nodes
    capacity := hInv.capacity
    productCursor := hInv.productCursor
    weightedCursor := hInv.weightedCursor
    productStride := hInv.productStride
    weightedStride := hInv.weightedStride
    nextWeightedCursor := hInv.nextWeightedCursor
    productCoefficients := hInv.productCoefficients
    weightedCoefficients := hInv.weightedCoefficients
    memory := hInv.memory
    indices := hInv.indices
    registers := hInv.registers }

theorem loop_execution (initial : MachineState) (k m K source weightsSource B remaining h : ℕ)
    (points weights : ℕ→ℂ) (hk : 32≤k) (hCount : h+remaining=K) (s : MachineState)
    (hpc : s.pc=address k 5) (hInv : TreeInvariant initial k m K source weightsSource B points weights h s) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ Halted (rootProgram k) final ∧
      final.pc=address k 12 ∧ ticks≤loopClock k K h remaining ∧
      TreeInvariant initial k m K source weightsSource B points weights K final := by
  induction remaining generalizing h s with
  | zero =>
    have hK : h=K := by omega
    subst h
    let final : MachineState := {s with pc := address k 12}
    have he : execute (rootProgram k) 1 s=some final := by
      simp [execute,step,hpc,guard_fetch,hInv.level,hInv.fixed.depth,final]
    exact ⟨1,final,he,root_halted k final rfl,rfl,le_rfl,
      invariant_at_pc initial s k m K source weightsSource B K (address k 12) points weights hInv⟩
  | succ remaining ih =>
    have hh : h<K := by omega
    have heGuard : execute (rootProgram k) 1 s=some {s with pc := address k 6} := by
      simp [execute,step,hpc,guard_fetch,hInv.level,hInv.fixed.depth,hh]
    obtain ⟨tb,atIncrement,heBody,hpIncrement,htBody,hFetch,hCounter,hLimit,hOne,hNext⟩ :=
      body_execution initial {s with pc := address k 6} k m K source weightsSource B h points weights hk hh rfl
        (invariant_at_pc initial s k m K source weightsSource B h (address k 6) points weights hInv)
    have heIncrement : execute (rootProgram k) 1 atIncrement=
        some (countedLoopBump atIncrement 3112 3108 (address k 5)) := by
      simp [execute,step,hFetch,countedLoopBump]
    obtain ⟨t,final,he,hhFinal,hpFinal,ht,hFinal⟩ := ih (h+1) (by omega)
      (countedLoopBump atIncrement 3112 3108 (address k 5)) rfl hNext
    have hTrace : execute (rootProgram k) (1+tb+1+t) s=some final := by
      rw [execute_add,execute_add,execute_add,heGuard,Option.bind_some,heBody,
        Option.bind_some,heIncrement,Option.bind_some,he]
    refine ⟨1+tb+1+t,final,hTrace,hhFinal,hpFinal,?_,hFinal⟩
    simp only [loopClock]
    omega

end NLAFFTClientPolynomialWeightedTreeLoop
