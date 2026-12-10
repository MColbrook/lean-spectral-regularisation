module

/- Attributed source port of PolynomialProductTreeRootExecutionWork; original pinned source SHA256 903bc226978afbe986c93c0de3b06f1c8c2264336bcd5650a35086155fb38cdd. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTreeRootLoopWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTreeRootExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientPolynomialProductTreeRootProgram
  NLAFFTClientPolynomialProductTreeRootPrefix NLAFFTClientPolynomialProductTreeRootLoop NLAFFTClientPolynomialProductTreeRootInvariant
  NLAPolynomialProductTreeLayout NLAPolynomialProductTreeAlgebra

def treeClock (k m : ℕ) : ℕ :=
  3*Nat.clog 2 m+27*(2^Nat.clog 2 m)+42+loopClock k (Nat.clog 2 m) 0 (Nat.clog 2 m)

theorem rootProgram_correct (k m source B : ℕ) (hk : 32 ≤ k) (points : ℕ → ℂ)
    (hBefore : source+2*m ≤ B) (s : MachineState) (hpc : s.pc = 0)
    (hM : s.indices 0 = m) (hSource : s.indices 15 = source) (hB : s.indices 17 = B)
    (hWords : ∀ i < m, readComplex s.memory source i = points i) :
    ∃ steps final, execute (rootProgram k) steps s = some final ∧ Halted (rootProgram k) final ∧
      final.pc = address k 12 ∧ steps ≤ treeClock k m ∧
      m ≤ 2^Nat.clog 2 m ∧ final.indices 2201 = 2^Nat.clog 2 m ∧ final.indices 2202 = Nat.clog 2 m ∧
      final.indices 2204 = 1 ∧ final.indices 2205 = 2^Nat.clog 2 m+1 ∧
      final.indices 2206 = levelBase B (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m) ∧
      (∀ a ≤ Nat.clog 2 m, ∀ i < nodeCount (Nat.clog 2 m) a, ∀ c < coefficientCapacity a,
        readComplex final.memory
          (levelBase B (67*k+4) (Nat.clog 2 m) a+i*((67*k+4)*coefficientCapacity a)) c =
          (nodePolynomial m points a i).coeff c) ∧
      (∀ x, x < B ∨ levelBase B (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m+1) ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 2230 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨tp,ready,hePrefix,hpcReady,htPrefix,hCapacity,hReady⟩ :=
    prefix_execution k m source B hk points hBefore s hpc hM hSource hB hWords
  obtain ⟨tl,final,heLoop,hh,hpcFinal,htLoop,hFinal⟩ :=
    loop_execution s k m (Nat.clog 2 m) source B (Nat.clog 2 m) 0 points hk (by omega) ready hpcReady hReady
  have hTrace : execute (rootProgram k) (tp+tl) s = some final := by
    rw [execute_add,hePrefix,Option.bind_some,heLoop]
  refine ⟨tp+tl,final,hTrace,hh,hpcFinal,by unfold treeClock;omega,hCapacity,hFinal.fixed.leaves,hFinal.fixed.depth,
    ?_,hFinal.capacity,hFinal.sourceCursor,hFinal.coefficients,hFinal.memory,hFinal.indices,hFinal.registers⟩
  simpa only [nodeCount_last] using hFinal.nodes

theorem rootProgram_in_caller (before after : Program) (stop : Instruction)
    (k m source B : ℕ) (hk : 32 ≤ k) (points : ℕ → ℂ) (hBefore : source+2*m ≤ B)
    (s : MachineState) (hpc : s.pc = before.length)
    (hM : s.indices 0 = m) (hSource : s.indices 15 = source) (hB : s.indices 17 = B)
    (hWords : ∀ i < m, readComplex s.memory source i = points i) :
    ∃ steps final, execute (embedProgram before (rootProgram k) after stop) steps s = some final ∧
      (embedProgram before (rootProgram k) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+address k 12 ∧ steps ≤ treeClock k m ∧
      m ≤ 2^Nat.clog 2 m ∧ final.indices 2201 = 2^Nat.clog 2 m ∧ final.indices 2202 = Nat.clog 2 m ∧
      final.indices 2204 = 1 ∧ final.indices 2205 = 2^Nat.clog 2 m+1 ∧
      final.indices 2206 = levelBase B (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m) ∧
      (∀ a ≤ Nat.clog 2 m, ∀ i < nodeCount (Nat.clog 2 m) a, ∀ c < coefficientCapacity a,
        readComplex final.memory
          (levelBase B (67*k+4) (Nat.clog 2 m) a+i*((67*k+4)*coefficientCapacity a)) c =
          (nodePolynomial m points a i).coeff c) ∧
      (∀ x, x < B ∨ levelBase B (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m+1) ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 2230 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t,result,he,hh,hp,ht,hCapacity,hL,hK,hNodes,hCapacityRoot,hRoot,hRows,hm,hi,hr⟩ :=
    rootProgram_correct k m source B hk points hBefore initial rfl hM hSource hB hWords
  have hStart : relocateState before.length initial = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before (rootProgram k) after stop t initial result he
  rw [hStart] at hTrace
  exact ⟨t,relocateState before.length result,hTrace,
    embedProgram_halt_target before (rootProgram k) after stop result hh,
    by change before.length+result.pc = _;rw [hp],ht,hCapacity,hL,hK,hNodes,hCapacityRoot,hRoot,hRows,hm,hi,hr⟩

end NLAFFTClientPolynomialProductTreeRootExecution
