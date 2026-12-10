module

/- Reuse the full_resolvents ordinary-count Toom execution theorem, embedding
   its actual finite code in the Graeffe controller. No backend hypothesis is
   retained by this concrete call contract. -/
public import SpectralRegularisation.Implementation.GraeffeProgramControlWork
public import SpectralRegularisation.Implementation.ToomRootExecutionWork

@[expose] public section

noncomputable section
namespace NLAGraeffeConvolutionCall
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAGraeffeProgramControl

theorem convolution_call (k count source arena : ℕ) (hk : 2 ≤ k) (hCount : 0 < count)
    (hSeparate : source+2*count ≤ arena) (p q : Polynomial ℂ)
    (hp : p.degree < (count : WithBot ℕ)) (hq : q.degree < (count : WithBot ℕ))
    (s : MachineState) (hpc : s.pc = 37) (h0 : s.indices 0 = count)
    (h15 : s.indices 15 = source) (h16 : s.indices 16 = arena)
    (h17 : s.indices 17 = arena+2*count) (h18 : s.indices 18 = arena+2*count+4*count)
    (hP : ∀ i < count, readComplex s.memory source i = p.coeff i)
    (hQ : ∀ i < count, readComplex s.memory arena i = q.coeff i) :
    ∃ ticks final, execute (graeffeProgram (NLAToomRootProgram.rootProgram k)) ticks s = some final ∧
      (graeffeProgram (NLAToomRootProgram.rootProgram k))[final.pc]? =
        some (.indexLiteral 3104 0 (37+(NLAToomRootProgram.rootProgram k).length)) ∧
      ticks ≤ NLAToomRootExecution.rootClock k count ∧
      (∀ i < 2*count-1, readComplex final.memory (arena+2*count) i = (p*q).coeff i) ∧
      (∀ x, x < arena+2*count ∨ arena+2*count+4*count+NLAToomRootExecution.scratchWords k count ≤ x →
        final.memory x = s.memory x) ∧
      (∀ r, 1024 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  let code := NLAToomRootProgram.rootProgram k
  obtain ⟨ticks,final,hRun,hHalt,hPc,hWords,hMemory,hIndices,hReal,hClock⟩ :=
    NLAToomRootExecution.root_execution k count source arena (arena+2*count) hk hCount p q hp hq
      (Or.inl (by omega)) (Or.inl (by omega)) {s with pc := 0} rfl h0 h15 h16 h17 h18 hP hQ
  have hStart : relocateState beforeProduct.length {s with pc := 0} = s := by
    change {s with pc := beforeProduct.length+0} = s
    rw [beforeProduct_length,Nat.add_zero,←hpc]
  have hAll := embedProgram_execute beforeProduct code (afterProduct code)
    (.indexLiteral 3104 0 (37+code.length)) ticks {s with pc := 0} final hRun
  rw [hStart,←program_as_product code] at hAll
  have hFetch := embedProgram_halt_target beforeProduct code (afterProduct code)
    (.indexLiteral 3104 0 (37+code.length)) final hHalt
  rw [←program_as_product code] at hFetch
  exact ⟨ticks,relocateState beforeProduct.length final,hAll,hFetch,hClock,hWords,hMemory,hIndices,hReal⟩

end NLAGraeffeConvolutionCall
end
