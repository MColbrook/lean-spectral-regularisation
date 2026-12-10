module

/- Attributed source port of PolynomialProductTreeWork; original pinned source SHA256 d8d7afdaa834a196d22bff0fb01463269be176b1403185ddd1d962f0d52586d5. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTreeRootExecutionWork
public import SpectralRegularisation.Implementation.PolynomialProductTreeProductWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTree
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientPolynomialProductTreeRootProgram
  NLAFFTClientPolynomialProductTreeRootExecution NLAPolynomialProductTreeLayout NLAPolynomialProductTreeAlgebra
  NLAPolynomialProductTreeProduct

theorem treeProgram_correct (k m source B : ℕ) (hk : 32 ≤ k) (points : ℕ → ℂ)
    (hBefore : source+2*m ≤ B) (s : MachineState) (hpc : s.pc = 0)
    (hM : s.indices 0 = m) (hSource : s.indices 15 = source) (hB : s.indices 17 = B)
    (hWords : ∀ i < m, readComplex s.memory source i = points i) :
    ∃ steps final, execute (rootProgram k) steps s = some final ∧ Halted (rootProgram k) final ∧
      final.pc = address k 12 ∧ steps ≤ treeClock k m ∧
      m ≤ final.indices 2201 ∧ final.indices 2201 < 2*max 1 m ∧
      final.indices 2201 = 2^Nat.clog 2 m ∧ final.indices 2202 = Nat.clog 2 m ∧
      final.indices 2204 = 1 ∧ final.indices 2205 = 2^Nat.clog 2 m+1 ∧
      final.indices 2206 = levelBase B (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m) ∧
      (pointProduct m points).Monic ∧ (pointProduct m points).natDegree = m ∧
      (∀ c < final.indices 2205, readComplex final.memory (final.indices 2206) c = (pointProduct m points).coeff c) ∧
      (∀ a ≤ Nat.clog 2 m, ∀ i < nodeCount (Nat.clog 2 m) a, ∀ c < coefficientCapacity a,
        readComplex final.memory
          (levelBase B (67*k+4) (Nat.clog 2 m) a+i*((67*k+4)*coefficientCapacity a)) c =
          (nodePolynomial m points a i).coeff c) ∧
      (∀ i < m, readComplex final.memory source i = points i) ∧
      (∀ x, x < B ∨ levelBase B (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m+1) ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 2230 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨t,final,he,hh,hp,ht,hSize,hL,hK,hNodes,hCapacity,hRoot,hRows,hm,hi,hr⟩ :=
    rootProgram_correct k m source B hk points hBefore s hpc hM hSource hB hWords
  have hUpper : 2^Nat.clog 2 m < 2*max 1 m := by
    simpa only [NLAFixedArityToom.paddedCount,NLAFixedArityToom.paddingLevel] using
      NLAFixedArityToom.paddedCount_lt_radix_mul 2 m (by decide)
  refine ⟨t,final,he,hh,hp,ht,by rw [hL];exact hSize,by rw [hL];exact hUpper,hL,hK,hNodes,hCapacity,hRoot,
    pointProduct_monic m points,pointProduct_natDegree m points,?_,hRows,?_,hm,hi,hr⟩
  · intro c hc
    rw [hRoot]
    have hw := hRows (Nat.clog 2 m) le_rfl 0 (by simp [nodeCount_last]) c (by simpa only [hCapacity,coefficientCapacity] using hc)
    simpa only [Nat.zero_mul,Nat.add_zero,root_eq_pointProduct m (Nat.clog 2 m) points hSize] using hw
  · have hLow : ∀ x, x < B → final.memory x = s.memory x := fun x hx => hm x (Or.inl hx)
    intro i hi
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory final.memory source m B hLow hBefore i hi).trans
      (hWords i hi)

theorem treeProgram_in_caller (before after : Program) (stop : Instruction)
    (k m source B : ℕ) (hk : 32 ≤ k) (points : ℕ → ℂ) (hBefore : source+2*m ≤ B)
    (s : MachineState) (hpc : s.pc = before.length)
    (hM : s.indices 0 = m) (hSource : s.indices 15 = source) (hB : s.indices 17 = B)
    (hWords : ∀ i < m, readComplex s.memory source i = points i) :
    ∃ steps final, execute (embedProgram before (rootProgram k) after stop) steps s = some final ∧
      (embedProgram before (rootProgram k) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+address k 12 ∧ steps ≤ treeClock k m ∧
      m ≤ final.indices 2201 ∧ final.indices 2201 < 2*max 1 m ∧
      final.indices 2201 = 2^Nat.clog 2 m ∧ final.indices 2202 = Nat.clog 2 m ∧
      final.indices 2204 = 1 ∧ final.indices 2205 = 2^Nat.clog 2 m+1 ∧
      final.indices 2206 = levelBase B (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m) ∧
      (pointProduct m points).Monic ∧ (pointProduct m points).natDegree = m ∧
      (∀ c < final.indices 2205, readComplex final.memory (final.indices 2206) c = (pointProduct m points).coeff c) ∧
      (∀ a ≤ Nat.clog 2 m, ∀ i < nodeCount (Nat.clog 2 m) a, ∀ c < coefficientCapacity a,
        readComplex final.memory
          (levelBase B (67*k+4) (Nat.clog 2 m) a+i*((67*k+4)*coefficientCapacity a)) c =
          (nodePolynomial m points a i).coeff c) ∧
      (∀ i < m, readComplex final.memory source i = points i) ∧
      (∀ x, x < B ∨ levelBase B (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m+1) ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 2230 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t,result,he,hh,hp,ht,hSize,hUpper,hL,hK,hNodes,hCapacity,hRoot,hMonic,hDegree,hCoeffs,hRows,hPoints,hm,hi,hr⟩ :=
    treeProgram_correct k m source B hk points hBefore initial rfl hM hSource hB hWords
  have hStart : relocateState before.length initial = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before (rootProgram k) after stop t initial result he
  rw [hStart] at hTrace
  exact ⟨t,relocateState before.length result,hTrace,
    embedProgram_halt_target before (rootProgram k) after stop result hh,
    by change before.length+result.pc = _;rw [hp],ht,hSize,hUpper,hL,hK,hNodes,hCapacity,hRoot,
    hMonic,hDegree,hCoeffs,hRows,hPoints,hm,hi,hr⟩

end NLAFFTClientPolynomialProductTree
