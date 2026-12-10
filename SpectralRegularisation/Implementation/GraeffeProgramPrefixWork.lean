module

public import SpectralRegularisation.Implementation.GraeffeProgramCachesWork

@[expose] public section

noncomputable section
namespace NLAGraeffeProgramPrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAGraeffeProgramControl NLAGraeffeProgramCaches

/-- The actual first stage creates p(-X), computes the normalizing sign and
    supplies ordinary convolution arguments. No sign/trace witness is an input. -/
theorem prefix_correct (code : Program) (m source arena : ℕ) (p : Polynomial ℂ)
    (hp : p.degree < (m+1 : ℕ)) (hSeparate : source+2*(m+1) ≤ arena)
    (s : MachineState) (hpc : s.pc = 0) (hCount : s.indices 0 = m+1)
    (hSource : s.indices 15 = source) (hArena : s.indices 17 = arena)
    (hWords : ∀ i < m+1, readComplex s.memory source i = p.coeff i) :
    ∃ ticks final, execute (graeffeProgram code) ticks s = some final ∧ final.pc = 37 ∧
      ticks ≤ 13*(m+1)+25 ∧ Caches (m+1) source arena final ∧
      final.indices 0 = m+1 ∧ final.indices 1 = m+1 ∧
      final.indices 15 = source ∧ final.indices 16 = arena ∧
      final.indices 17 = arena+2*(m+1) ∧ final.indices 18 = arena+2*(m+1)+4*(m+1) ∧
      final.registers 32 = (-1 : ℝ)^m ∧
      (∀ i < m+1, readComplex final.memory source i = p.coeff i) ∧
      (∀ i < m+1, readComplex final.memory arena i = (p.comp (-Polynomial.X)).coeff i) ∧
      (∀ x, x < arena ∨ arena+2*(m+1) ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 3107 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 33 ≤ r → final.registers r = s.registers r) := by
  have hCache := Caches.prefix (m+1) source arena s hCount hSource hArena
  obtain ⟨_,ta,a,haRun,haStop,haPc,haClock,haCount,haCounter,haSign,haNeg,haWords,haMemory,haIndices,haReal⟩ :=
    NLAPolynomialAntipodalProgram.antipodalProgram_polynomial_in_caller prefixCode (afterAntipodal code)
      (.indexLiteral 3104 0 29) (m+1) source arena p hp (Or.inl hSeparate) (prefixState s)
      (by simp [prefixState,prefixCode_length]) (by simp [prefixState,hCount])
      (by simp [prefixState,hSource]) (by simp [prefixState,hArena]) hWords
  rw [←program_as_antipodal code] at haRun haStop
  have hCacheA : Caches (m+1) source arena a := hCache.transfer (by
    intro r hr;exact haIndices r (by omega))
  have hBridge := product_bridge_execute code a haStop
  have hTrace : execute (graeffeProgram code) (8+ta+9) s = some (productReady a) := by
    rw [show 8+ta+9 = 8+(ta+9) by omega,execute_add,setup_execute code s hpc,Option.bind_some,
      execute_add,haRun,Option.bind_some,hBridge]
  obtain ⟨h0,h1,h15,h16,h17,h18⟩ := productReady_arguments hCacheA
  refine ⟨8+ta+9,productReady a,hTrace,rfl,by omega,hCacheA.productReady,
    h0,h1,h15,h16,h17,h18,?_,?_,haWords,haMemory,?_,?_⟩
  · change a.registers 0*a.registers 1 = _
    exact NLAPolynomialAntipodalProgram.normalization_sign m a haSign haNeg
  · intro i hi
    change readComplex a.memory source i = _
    rw [readComplex_frame (prefixState s).memory a.memory source arena (2*(m+1)) i haMemory
      (Or.inl (by omega))]
    exact hWords i hi
  · intro r hr
    rw [(controller_high_indices code a r hr).2.1,haIndices r (by omega)]
    exact (controller_high_indices code s r hr).1
  · intro r hr
    rw [controller_high_registers a r hr,haReal r (by omega)]
    rfl

end NLAGraeffeProgramPrefix
end
