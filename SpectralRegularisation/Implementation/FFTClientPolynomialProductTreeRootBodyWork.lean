module

/- Attributed source port of PolynomialProductTreeRootBodyWork; original pinned source SHA256 d29f66095eb8e3665fb4dbb72ed175787a98935aff768844dc3b3ae59af888be. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTreeRootInvariantWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTreeRootBody
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientPolynomialProductTreeRootProgram
  NLAFFTClientPolynomialProductTreeRootSetup NLAFFTClientPolynomialProductTreeRootCalls
  NLAFFTClientPolynomialProductTreeRootInvariant NLAPolynomialProductTreeLayout NLAPolynomialProductTreeAlgebra

def bodyClock (k K h : ℕ) : ℕ :=
  3*nodeCount K (h+1)+nodeCount K (h+1)*(NLAQuotientProductClientBackend.rootClock k (coefficientCapacity h)+12)+40

theorem body_execution (initial s : MachineState) (k m K source B h : ℕ) (points : ℕ → ℂ)
    (hk : 32 ≤ k) (hh : h < K) (hpc : s.pc = address k 6)
    (hInv : TreeInvariant initial k m K source B points h s) :
    ∃ steps final, execute (rootProgram k) steps s = some final ∧ final.pc = address k 11 ∧
      steps ≤ bodyClock k K h ∧ (rootProgram k)[final.pc]? = some (.indexAdd 2203 2203 2215 (address k 5)) ∧
      final.indices 2203 = h ∧ final.indices 2202 = K ∧ final.indices 2215 = 1 ∧
      TreeInvariant initial k m K source B points (h+1) (countedLoopBump final 2203 2215 (address k 5)) := by
  let D := 67*k+4
  let P := coefficientCapacity h
  let M := nodeCount K (h+1)
  let halfArgs := prepared k 6 7 halfAssignments s
  have heHalf : execute (rootProgram k) 3 s = some halfArgs :=
    setup_execution k 6 7 halfAssignments (by decide) rfl s hpc
  have hHalf64 : halfArgs.indices 64 = 2*M := by
    exact (half_values {s with pc := 0}).trans (hInv.nodes.trans (nodeCount_succ K h hh))
  obtain ⟨quotient,heQuotient,hpcQuotient,hM,hQuotMemory,hQuotRegisters,hQuotIndices⟩ :=
    quotient_execution k M halfArgs rfl hHalf64
  have hQuotHigh (r : ℕ) (hr : 2200 ≤ r) : quotient.indices r = s.indices r :=
    (hQuotIndices r (by omega) (by omega) (by omega) (by omega)).trans
      (setup_index k 6 7 r halfAssignments s (by simp [halfAssignments,NLANaturalIndexCode.destination];omega))
  let args := prepared k 8 9 parentAssignments quotient
  have heArgs : execute (rootProgram k) 11 quotient = some args :=
    setup_execution k 8 9 parentAssignments (by decide) rfl quotient hpcQuotient
  obtain ⟨hArgM,hArgP,hArgSource,hArgOutput,hArgStride,hArgCapacityNext,hArgStrideNext,hArgOutStride⟩ :=
    parent_values {quotient with pc := 0}
  change args.indices 2213 = 2*quotient.indices 2205-quotient.indices 2215 at hArgCapacityNext
  change args.indices 2214 = quotient.indices 2212*(2*quotient.indices 2205-quotient.indices 2215) at hArgStrideNext
  change args.indices 2085 = quotient.indices 2212*(2*quotient.indices 2205-quotient.indices 2215) at hArgOutStride
  have hArgHigh (r : ℕ) (hr : 2200 ≤ r) (h13 : r ≠ 2213) (h14 : r ≠ 2214) :
      args.indices r = s.indices r :=
    (setup_index k 8 9 r parentAssignments quotient
      (by simp [parentAssignments,NLANaturalIndexCode.destination];omega)).trans (hQuotHigh r hr)
  have hMArgs : args.indices 2080 = M := hArgM.trans hM
  have hPArgs : args.indices 2081 = P := hArgP.trans ((hQuotHigh 2205 (by decide)).trans hInv.capacity)
  have hSourceArgs : args.indices 2082 = levelBase B D K h :=
    hArgSource.trans ((hQuotHigh 2206 (by decide)).trans hInv.sourceCursor)
  have hOutputArgs : args.indices 2083 = levelBase B D K (h+1) :=
    hArgOutput.trans ((hQuotHigh 2208 (by decide)).trans hInv.nextCursor)
  have hStrideArgs : args.indices 2084 = D*P :=
    hArgStride.trans ((hQuotHigh 2207 (by decide)).trans hInv.stride)
  have hCapNext : args.indices 2213 = coefficientCapacity (h+1) := by
    rw [hArgCapacityNext,hQuotHigh 2205 (by decide),hQuotHigh 2215 (by decide),hInv.capacity,hInv.fixed.one]
    exact (coefficientCapacity_succ h).symm
  have hNextStride : args.indices 2214 = D*coefficientCapacity (h+1) := by
    rw [hArgStrideNext,hQuotHigh 2212 (by decide),hQuotHigh 2205 (by decide),hQuotHigh 2215 (by decide),
      hInv.fixed.scale,hInv.capacity,hInv.fixed.one,←coefficientCapacity_succ]
  have hOutStrideArgs : args.indices 2085 = D*coefficientCapacity (h+1) := by
    rw [hArgOutStride,hQuotHigh 2212 (by decide),hQuotHigh 2205 (by decide),hQuotHigh 2215 (by decide),
      hInv.fixed.scale,hInv.capacity,hInv.fixed.one,←coefficientCapacity_succ]
  have hArgsMemory : args.memory = s.memory :=
    (setup_memory k 8 9 parentAssignments quotient).trans
      (hQuotMemory.trans (setup_memory k 6 7 halfAssignments s))
  have hD : 2 ≤ D := by dsimp only [D];omega
  have hP : 0 < P := Nat.succ_pos _
  have hInStride : 2*P ≤ D*P := Nat.mul_le_mul_right P hD
  have hOutStride : D*P ≤ D*coefficientCapacity (h+1) := by
    apply Nat.mul_le_mul_left
    rw [coefficientCapacity_succ]
    change P ≤ 2*P-1
    omega
  have hBefore : levelBase B D K h+2*M*(D*P) ≤ levelBase B D K (h+1) :=
    le_of_eq (parent_inputs_end B D K h hh)
  have hWords : ∀ i < 2*M, ∀ c < P,
      readComplex args.memory (levelBase B D K h+i*(D*P)) c = (nodePolynomial m points h i).coeff c := by
    intro i hi c hc
    rw [hArgsMemory]
    exact hInv.coefficients h le_rfl i (by rw [nodeCount_succ K h hh];exact hi) c hc
  obtain ⟨t,products,heProducts,hpcProducts,htProducts,hCountProducts,hRows,hProductMemory,hProductIndices,hProductRegisters⟩ :=
    parent_execution k P M (levelBase B D K h) (levelBase B D K (h+1)) (D*P)
      (D*coefficientCapacity (h+1)) hk hP (nodePolynomial m points h)
      (fun i hi => nodePolynomial_degree m points h i) hInStride hOutStride hBefore args rfl
      hMArgs hPArgs hSourceArgs hOutputArgs hStrideArgs hOutStrideArgs hWords
  rw [hArgsMemory] at hProductMemory
  have hProductsHigh (r : ℕ) (hr : 2200 ≤ r) (h13 : r ≠ 2213) (h14 : r ≠ 2214) :
      products.indices r = s.indices r := (hProductIndices r (by omega)).trans (hArgHigh r hr h13 h14)
  have hProductsCap : products.indices 2213 = coefficientCapacity (h+1) :=
    (hProductIndices 2213 (by decide)).trans hCapNext
  have hProductsStride : products.indices 2214 = D*coefficientCapacity (h+1) :=
    (hProductIndices 2214 (by decide)).trans hNextStride
  let final := prepared k 10 11 advanceAssignments products
  have heAdvance : execute (rootProgram k) 8 products = some final :=
    setup_execution k 10 11 advanceAssignments (by decide) rfl products hpcProducts
  obtain ⟨hFinalNodes,hFinalCapacity,hFinalSource,hFinalStride,hFinalNext⟩ := advance_values {products with pc := 0}
  change final.indices 2208 = products.indices 2208+products.indices 2086*products.indices 2214 at hFinalNext
  have hFixedArgs : FixedData k m K source B args :=
    FixedData.transfer k m K source B s args hInv.fixed (by
      intro r hr
      exact hArgHigh r (fixedSlots_high r hr) (by simp [fixedSlots] at hr;omega) (by simp [fixedSlots] at hr;omega))
  have hFixedProducts : FixedData k m K source B products :=
    FixedData.transfer k m K source B args products hFixedArgs
      (fun r hr => hProductIndices r (by have h := fixedSlots_high r hr;omega))
  have hFixed : FixedData k m K source B final :=
    FixedData.transfer k m K source B products final hFixedProducts
      (setup_fixed_frame k 10 11 advanceAssignments products (Or.inr (Or.inr (Or.inr rfl))))
  have hCounter : final.indices 2203 = h :=
    (setup_index k 10 11 2203 advanceAssignments products (by simp [advanceAssignments,NLANaturalIndexCode.destination])).trans
      ((hProductsHigh 2203 (by decide) (by decide) (by decide)).trans hInv.level)
  have hFinalSource' : final.indices 2206 = levelBase B D K (h+1) :=
    hFinalSource.trans ((hProductsHigh 2208 (by decide) (by decide) (by decide)).trans hInv.nextCursor)
  have hFinalNext' : final.indices 2208 = levelBase B D K (h+2) := by
    rw [hFinalNext,hCountProducts,hProductsStride,hProductsHigh 2208 (by decide) (by decide) (by decide),hInv.nextCursor]
    exact (levelBase_succ B D K (h+1)).symm
  have hEnd : levelBase B D K (h+1)+M*(D*coefficientCapacity (h+1)) = levelBase B D K (h+2) :=
    (levelBase_succ B D K (h+1)).symm
  rw [hEnd] at hProductMemory
  have hBump (r : ℕ) (hr : r ≠ 2203) :
      (countedLoopBump final 2203 2215 (address k 5)).indices r = final.indices r := by
    simp [countedLoopBump,Function.update_of_ne hr]
  have hTrace : execute (rootProgram k) (3+(3*M+6)+11+t+8) s = some final := by
    rw [execute_add,execute_add,execute_add,execute_add,heHalf,Option.bind_some,heQuotient,
      Option.bind_some,heArgs,Option.bind_some,heProducts,Option.bind_some,heAdvance]
  refine ⟨3+(3*M+6)+11+t+8,final,hTrace,rfl,by dsimp only [bodyClock,M,P] at *;omega,
    increment_fetch k,hCounter,hFixed.depth,hFixed.one,?_⟩
  refine {
    fixed := FixedData.transfer k m K source B final _ hFixed (by intro r hr;exact hBump r (by simp [fixedSlots] at hr;omega))
    level := ?_
    nodes := (hBump 2204 (by decide)).trans (hFinalNodes.trans hCountProducts)
    capacity := (hBump 2205 (by decide)).trans (hFinalCapacity.trans hProductsCap)
    sourceCursor := (hBump 2206 (by decide)).trans hFinalSource'
    stride := (hBump 2207 (by decide)).trans (hFinalStride.trans hProductsStride)
    nextCursor := (hBump 2208 (by decide)).trans hFinalNext'
    coefficients := ?_
    memory := ?_
    indices := ?_
    registers := ?_ }
  · simp [countedLoopBump,hCounter,hFixed.one]
  · intro a ha i hi c hc
    change readComplex final.memory _ c = _
    rw [setup_memory]
    by_cases hOld : a ≤ h
    · exact (previous_level_preserved s.memory products.memory B D K h a i hD hOld hi
        (fun x hx => hProductMemory x (Or.inl hx)) c hc).trans (hInv.coefficients a hOld i hi c hc)
    · have haNext : a = h+1 := by omega
      subst a
      have hw := hRows i hi c (by rw [←coefficientCapacity_succ];exact hc)
      simpa only [nodePolynomial_succ] using hw
  · intro x hx
    change final.memory x = initial.memory x
    rw [setup_memory]
    exact extended_tree_memory initial.memory s.memory products.memory B D K h hInv.memory hProductMemory x hx
  · intro r hr
    exact (hBump r (by omega)).trans
      ((setup_high_frame k 10 11 r advanceAssignments products hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).trans
        ((hProductIndices r (by omega)).trans
          ((hArgHigh r (by omega) (by omega) (by omega)).trans (hInv.indices r hr))))
  · intro r hr
    change final.registers r = initial.registers r
    exact (congrFun (setup_registers k 10 11 advanceAssignments products) r).trans
      ((hProductRegisters r hr).trans
        ((congrFun (setup_registers k 8 9 parentAssignments quotient) r).trans
          ((congrFun hQuotRegisters r).trans
            ((congrFun (setup_registers k 6 7 halfAssignments s) r).trans (hInv.registers r hr)))))

end NLAFFTClientPolynomialProductTreeRootBody
