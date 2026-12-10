module

/- Attributed higher-client port of ReferenceCauchyPencilInterpolationCallerWork; original
guarded source SHA256 d93032de6b7a3909e97c47365e4de5bdc77e9596f96e98ad7c662c6b89b4fa73.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilInterpolationRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilInterpolationCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAReferenceCauchyPencilLayout NLAFFTClientReferenceCauchyPencilKTableFrames
open NLAFFTClientReferenceCauchyPencilKSMatrixFrames
open NLAFFTClientReferenceCauchyPencilInterpolationProgram NLAFFTClientReferenceCauchyPencilInterpolationCalls
open NLAFFTClientReferenceCauchyPencilInterpolationData

open NLAFFTClientReferenceCauchyPencilInterpolationRoot
open NLAFFTClientReferenceCauchyPencilInterpolationCoefficients (resultPolynomial)

structure CallerOutput (before after : Program) (stop : Instruction) (radix n k lambda K L R B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (embedProgram before (interpolationProgram radix) after stop) ticks initial=some final
  target : (embedProgram before (interpolationProgram radix) after stop)[final.pc]?=some stop
  count : final.indices 0=samples n
  size : final.indices 1=k
  output : final.indices 15=B
  outputEnd : final.indices 16=liveEnd n B
  liveFrontier : final.indices 17=liveEnd n B
  scratchStart : final.indices 18=liveEnd n B
  coefficients : ∀i,i < samples n →
    readComplex final.memory B i=(resultPolynomial n k lambda K L R initial.memory).coeff i
  degree : (resultPolynomial n k lambda K L R initial.memory).degree < (samples n : WithBot ℕ)
  memory : ∀x,x < B ∨ scratchEnd radix n k B≤x → final.memory x=initial.memory x
  indices : ∀i,49200≤ i → final.indices i=initial.indices i
  reals : ∀i,32≤ i → final.registers i=initial.registers i
  clock : ticks≤NLAFFTClientReferenceCauchyPencilInterpolationProgram.clock radix n k

theorem interpolationProgram_in_caller (before after : Program) (stop : Instruction) (radix n k lambda K L R B : ℕ) (hRadix : 32≤radix)
    (s : MachineState) (hp : s.pc=before.length)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hLambda : lambda+2*n≤B) (hKs : K+2*k*k≤B)
    (hLs : L+2*k*n≤B) (hRs : R+2*n*k≤B)
    (hNorm : ∀i,i < n → ‖readComplex s.memory lambda i‖≤2) :
    ∃ticks final,CallerOutput before after stop radix n k lambda K L R B ticks s final := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨ticks,final,h⟩:=interpolationProgram_correct radix n k lambda K L R B hRadix initial rfl
    hn hk hlambda hK hL hR hB hLambda hKs hLs hRs hNorm
  have hs : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have ht:=embedProgram_execute before (interpolationProgram radix) after stop ticks initial final h.execution
  rw [hs] at ht
  exact ⟨ticks,relocateState before.length final,ht,
    embedProgram_halt_target before (interpolationProgram radix) after stop final h.halted,
    h.count,h.size,h.output,h.outputEnd,h.liveFrontier,h.scratchStart,h.coefficients,h.degree,h.memory,h.indices,h.reals,h.clock⟩

end NLAFFTClientReferenceCauchyPencilInterpolationCaller
