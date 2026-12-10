module

/- Attributed source port of PolynomialProductTreeRootLoopWork; original pinned source SHA256 6dc156fa494292a05b668be81a50575507bf8471553fecf3fc6449ba41a30d29. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTreeRootPrefixWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTreeRootBodyWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTreeRootLoop
open DeterministicSpectralRegularisation NLAFFTClientPolynomialProductTreeRootProgram
  NLAFFTClientPolynomialProductTreeRootInvariant NLAFFTClientPolynomialProductTreeRootBody

def loopClock (k K : ℕ) : ℕ → ℕ → ℕ
  | _,0 => 1
  | h,r+1 => bodyClock k K h+2+loopClock k K (h+1) r

theorem invariant_at_pc (initial s : MachineState) (k m K source B h pc : ℕ) (points : ℕ → ℂ)
    (hInv : TreeInvariant initial k m K source B points h s) :
    TreeInvariant initial k m K source B points h {s with pc := pc} := by
  exact {
    fixed := FixedData.transfer k m K source B s _ hInv.fixed (by intro r hr;rfl)
    level := hInv.level
    nodes := hInv.nodes
    capacity := hInv.capacity
    sourceCursor := hInv.sourceCursor
    stride := hInv.stride
    nextCursor := hInv.nextCursor
    coefficients := hInv.coefficients
    memory := hInv.memory
    indices := hInv.indices
    registers := hInv.registers }

theorem loop_execution (initial : MachineState) (k m K source B remaining h : ℕ) (points : ℕ → ℂ)
    (hk : 32 ≤ k) (hCount : h+remaining = K) (s : MachineState)
    (hpc : s.pc = address k 5) (hInv : TreeInvariant initial k m K source B points h s) :
    ∃ steps final, execute (rootProgram k) steps s = some final ∧ Halted (rootProgram k) final ∧
      final.pc = address k 12 ∧ steps ≤ loopClock k K h remaining ∧
      TreeInvariant initial k m K source B points K final := by
  induction remaining generalizing h s with
  | zero =>
    have hK : h = K := by omega
    subst h
    let final : MachineState := {s with pc := address k 12}
    have he : execute (rootProgram k) 1 s = some final := by
      simp [execute,step,hpc,guard_fetch,hInv.level,hInv.fixed.depth,final]
    exact ⟨1,final,he,root_halted k final rfl,rfl,le_rfl,
      invariant_at_pc initial s k m K source B K (address k 12) points hInv⟩
  | succ remaining ih =>
    have hh : h < K := by omega
    have heGuard : execute (rootProgram k) 1 s = some {s with pc := address k 6} := by
      simp [execute,step,hpc,guard_fetch,hInv.level,hInv.fixed.depth,hh]
    obtain ⟨tb,atIncrement,heBody,hpcIncrement,htBody,hFetch,hCounter,hLimit,hOne,hNext⟩ :=
      body_execution initial {s with pc := address k 6} k m K source B h points hk hh rfl
        (invariant_at_pc initial s k m K source B h (address k 6) points hInv)
    have heIncrement : execute (rootProgram k) 1 atIncrement =
        some (countedLoopBump atIncrement 2203 2215 (address k 5)) := by
      simp [execute,step,hFetch,countedLoopBump]
    obtain ⟨t,final,he,hhFinal,hpcFinal,ht,hFinal⟩ := ih (h+1) (by omega)
      (countedLoopBump atIncrement 2203 2215 (address k 5)) rfl hNext
    have hTrace : execute (rootProgram k) (1+tb+1+t) s = some final := by
      rw [execute_add,execute_add,execute_add,heGuard,Option.bind_some,heBody,
        Option.bind_some,heIncrement,Option.bind_some,he]
    refine ⟨1+tb+1+t,final,hTrace,hhFinal,hpcFinal,?_,hFinal⟩
    simp only [loopClock]
    omega

end NLAFFTClientPolynomialProductTreeRootLoop
