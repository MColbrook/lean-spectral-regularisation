module

/- Attributed higher-client port of ReferenceCauchyPencilValuesCallerWork; original guarded
source SHA256 f575d9f569daa7dae04815b14cd7420a5d332f6f7ab792e3b7658f9e28582328. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilValuesRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilValuesCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAReferenceCauchyPencilLayout NLAFFTClientReferenceCauchyPencilKTableFrames
open NLAFFTClientReferenceCauchyPencilKSMatrixFrames
open NLAFFTClientReferenceCauchyPencilValuesProgram NLAFFTClientReferenceCauchyPencilValuesCalls
open NLAFFTClientReferenceCauchyPencilValuesData

open NLAFFTClientReferenceCauchyPencilValuesRoot

structure CallerOutput (before after : Program) (stop : Instruction) (radix n k lambda K L R B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (embedProgram before (valuesProgram radix) after stop) ticks initial=some final
  target : (embedProgram before (valuesProgram radix) after stop)[final.pc]?=some stop
  count : final.indices 0=samples n
  size : final.indices 1=k
  output : final.indices 15=outputBase radix n k B
  outputEnd : final.indices 16=outputBase radix n k B+2*samples n
  frontier : final.indices 17=finalEnd radix n k B
  peak : final.indices 18=finalEnd radix n k B
  values : ∀j,j < samples n →
    readComplex final.memory (outputBase radix n k B) j=
      pencilValue n k lambda K L R j initial.memory
  memory : ∀x,x < B ∨ finalEnd radix n k B≤x → final.memory x=initial.memory x
  indices : ∀i,48800≤ i → final.indices i=initial.indices i
  reals : ∀i,32≤ i → final.registers i=initial.registers i
  clock : ticks≤NLAFFTClientReferenceCauchyPencilValuesProgram.clock radix n k

theorem valuesProgram_in_caller (before after : Program) (stop : Instruction) (radix n k lambda K L R B : ℕ) (hRadix : 32≤radix)
    (s : MachineState) (hp : s.pc=before.length)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hLambda : lambda+2*n≤B) (hKs : K+2*k*k≤B)
    (hLs : L+2*k*n≤B) (hRs : R+2*n*k≤B)
    (hNorm : ∀i,i < n → ‖readComplex s.memory lambda i‖≤2) :
    ∃ticks final,CallerOutput before after stop radix n k lambda K L R B ticks s final := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨ticks,final,h⟩:=valuesProgram_correct radix n k lambda K L R B hRadix initial rfl
    hn hk hlambda hK hL hR hB hLambda hKs hLs hRs hNorm
  have hs : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have ht:=embedProgram_execute before (valuesProgram radix) after stop ticks initial final h.execution
  rw [hs] at ht
  exact ⟨ticks,relocateState before.length final,ht,
    embedProgram_halt_target before (valuesProgram radix) after stop final h.halted,
    h.count,h.size,h.output,h.outputEnd,h.frontier,h.peak,h.values,h.memory,h.indices,h.reals,h.clock⟩

end NLAFFTClientReferenceCauchyPencilValuesCaller
