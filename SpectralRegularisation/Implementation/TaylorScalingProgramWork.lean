module

/- Actual polynomial inputs to the two exact factorial-convolution operands.
   Every factorial/power coefficient is produced by the counted ordinary loop. -/
public import SpectralRegularisation.Implementation.TaylorScalingLoopWork
public import SpectralRegularisation.Implementation.TaylorConvolutionAlgebraWork

@[expose] public section

noncomputable section
namespace NLATaylorScalingProgram
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
open NLATaylorScalingMachine NLATaylorFactorialAlgebra NLATaylorConvolutionAlgebra

theorem scalingProgram_polynomial_correct (m source F G : ℕ) (p : ℂ[X]) (c : ℂ)
    (hSF : source+2*(m+1) ≤ F) (hFG : F+2*(m+1) ≤ G) (initial : MachineState)
    (hpc : initial.pc=0) (hCount : initial.indices 0=m+1) (hSource : initial.indices 15=source)
    (hF : initial.indices 16=F) (hG : initial.indices 17=G) (hCenter : center initial=c)
    (hWords : ∀ i < m+1, readComplex initial.memory source i=p.coeff i) :
    ∃ ticks final, execute scalingProgram ticks initial=some final ∧ Halted scalingProgram final ∧
      final.pc=40 ∧ ticks ≤ 28*m+41 ∧ final.indices 0=m+1 ∧
      final.indices 16=F ∧ final.indices 17=G ∧
      (∀ i < m+1, readComplex final.memory F i=(weightedReverse m p).coeff i) ∧
      (∀ i < m+1, readComplex final.memory G i=(exponentialPrefix m c).coeff i) ∧
      (∀ i < m+1, readComplex final.memory source i=p.coeff i) ∧
      (∀ x, (x < F ∨ F+2*(m+1) ≤ x) → (x < G ∨ G+2*(m+1) ≤ x) → final.memory x=initial.memory x) ∧
      (∀ r, 9 ≤ r → final.indices r=initial.indices r) ∧
      (∀ r, 9 ≤ r → final.registers r=initial.registers r) := by
  obtain ⟨ticks,final,he,hh,hp,ht,hN,hReverse,hForward,hMem,hIdx,hReal⟩ :=
    NLATaylorScalingLoop.scalingProgram_correct (m+1) source F G p.coeff c hSF hFG initial hpc
      hCount hSource hF hG hCenter hWords
  refine ⟨ticks,final,he,hh,hp,by omega,hN,(hIdx 16 (by decide)).trans hF,
    (hIdx 17 (by decide)).trans hG,?_,?_,?_,hMem,hIdx,hReal⟩
  · intro i hi
    have h := hReverse (m-i) (by omega)
    rw [show m+1-1-(m-i)=i by omega] at h
    rw [weightedReverse_coeff m i p (by omega)]
    exact h
  · intro i hi
    rw [exponentialPrefix_coeff,ite_eq_left (by omega : i ≤ m)]
    exact hForward i hi
  · intro i hi
    have hFrame : readComplex final.memory source i=readComplex initial.memory source i := by
      apply Complex.ext
      · exact hMem _ (Or.inl (by omega)) (Or.inl (by omega))
      · exact hMem _ (Or.inl (by omega)) (Or.inl (by omega))
    exact hFrame.trans (hWords i hi)

theorem scalingProgram_polynomial_in_caller (before after : Program) (stop : Instruction)
    (m source F G : ℕ) (p : ℂ[X]) (c : ℂ)
    (hSF : source+2*(m+1) ≤ F) (hFG : F+2*(m+1) ≤ G) (initial : MachineState)
    (hpc : initial.pc=before.length) (hCount : initial.indices 0=m+1) (hSource : initial.indices 15=source)
    (hF : initial.indices 16=F) (hG : initial.indices 17=G) (hCenter : center initial=c)
    (hWords : ∀ i < m+1, readComplex initial.memory source i=p.coeff i) :
    ∃ ticks final, execute (embedProgram before scalingProgram after stop) ticks initial=some final ∧
      (embedProgram before scalingProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+40 ∧ ticks ≤ 28*m+41 ∧ final.indices 0=m+1 ∧
      final.indices 16=F ∧ final.indices 17=G ∧
      (∀ i < m+1, readComplex final.memory F i=(weightedReverse m p).coeff i) ∧
      (∀ i < m+1, readComplex final.memory G i=(exponentialPrefix m c).coeff i) ∧
      (∀ i < m+1, readComplex final.memory source i=p.coeff i) ∧
      (∀ x, (x < F ∨ F+2*(m+1) ≤ x) → (x < G ∨ G+2*(m+1) ≤ x) → final.memory x=initial.memory x) ∧
      (∀ r, 9 ≤ r → final.indices r=initial.indices r) ∧
      (∀ r, 9 ≤ r → final.registers r=initial.registers r) := by
  let start : MachineState := {initial with pc := 0}
  obtain ⟨ticks,result,he,hh,hp,ht,hN,hFout,hGout,hReverse,hForward,hInput,hMem,hIdx,hReal⟩ :=
    scalingProgram_polynomial_correct m source F G p c hSF hFG start rfl hCount hSource hF hG hCenter hWords
  have hStart : relocateState before.length start=initial := by
    change {initial with pc := before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before scalingProgram after stop ticks start result he
  rw [hStart] at hTrace
  exact ⟨ticks,relocateState before.length result,hTrace,embedProgram_halt_target before scalingProgram after stop result hh,
    by change before.length+result.pc=_;rw [hp],ht,hN,hFout,hGout,hReverse,hForward,hInput,hMem,hIdx,hReal⟩

end NLATaylorScalingProgram
end
