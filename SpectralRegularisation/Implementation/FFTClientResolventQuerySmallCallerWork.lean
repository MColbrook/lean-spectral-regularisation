module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQuerySmallCallerWork; original source SHA256
648ed4b15b76b02a7d1939557575911bcc9ba54a4a294037f32d6ddbefabc49b. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQuerySmallRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQuerySmallCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientReferenceCauchyQueryLayout
open NLAFFTClientResolventQuerySmallProgram NLAFFTClientResolventQuerySmallRoot
open NLAFFTClientResolventQueryProductFrames NLAFFTClientResolventQueryProductAlgebra
open NLAGeneralRectangularProductWords

structure CallerOutput (before after : Program) (stop : Instruction) (onLeft : Bool) (radix n k p count queries lambda K L R B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (embedProgram before (matrixProgram onLeft radix) after stop) ticks initial=some final
  target : (embedProgram before (matrixProgram onLeft radix) after stop)[final.pc]?=some stop
  queryCount : final.indices 0=count
  size : final.indices 1=k
  table : final.indices 15=productEnd n k B
  valueBase : final.indices 16=evaluationBase n k count (productEnd n k B)
  frontier : final.indices 17=tableEnd radix n k count B+2*count
  peak : final.indices 18=tableEnd radix n k count B+2*count
  values : ∀row, row < k → ∀column, column < k → ∀j, j < count →
    readComplex final.memory (productEnd n k B)
      (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j)=
        (if row=column then 1 else 0)-pencilValue onLeft n k p queries lambda K L R row column j initial.memory
  products : ∀row, row < NLAFFTClientResolventQueryProductProgram.productRows onLeft n k →
    ∀column, column < NLAFFTClientResolventQueryProductProgram.productCols onLeft n k →
    readComplex final.memory B (row*NLAFFTClientResolventQueryProductProgram.productCols onLeft n k+column)=
      entryValue initial.memory (NLAFFTClientResolventQueryProductProgram.productCols onLeft n k) p K L row column
  denominators : ∀j, j < count →
    readComplex final.memory (p0Base n k count (productEnd n k B)) j=
      (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex initial.memory lambda)).eval
        (readComplex initial.memory queries j)
  memory : ∀x, x < B ∨ tableEnd radix n k count B+2*count≤x →
    final.memory x=initial.memory x
  indices : ∀i,48200≤ i → final.indices i=initial.indices i
  reals : ∀i,32≤ i → final.registers i=initial.registers i
  clock : ticks≤NLAFFTClientResolventQuerySmallProgram.clock onLeft radix n k p count queries

theorem matrixProgram_in_caller (before after : Program) (stop : Instruction)
    (onLeft : Bool) (radix n k p count queries lambda K L R B : ℕ) (hRadix : 32≤radix)
    (s : MachineState) (hp : s.pc=before.length)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hinner : s.indices 47608=p) (hcount : s.indices 47609=count)
    (hqueries : s.indices 47610=queries)
    (hLambda : lambda+2*n≤B) (hKs : K+2*NLAFFTClientResolventQueryProductProgram.productRows onLeft n k*p≤B)
    (hLs : L+2*p*NLAFFTClientResolventQueryProductProgram.productCols onLeft n k≤B) (hRs : R+2*n*k≤B)
    (hQueries : queries+2*count≤B)
    (hAway : ∀j,j<count → ∀i,i<n → readComplex s.memory queries j≠readComplex s.memory lambda i) :
    ∃ticks final,CallerOutput before after stop onLeft radix n k p count queries lambda K L R B ticks s final := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨ticks,final,h⟩:=matrixProgram_correct onLeft
    radix n k p count queries lambda K L R B hRadix initial rfl
    hn hk hlambda hK hL hR hB hinner hcount hqueries
    hLambda hKs hLs hRs hQueries hAway
  have hs : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have ht:=embedProgram_execute before (matrixProgram onLeft radix) after stop
    ticks initial final h.execution
  rw [hs] at ht
  exact ⟨ticks,relocateState before.length final,ht,
    embedProgram_halt_target before (matrixProgram onLeft radix) after stop
      final h.halted,h.queryCount,h.size,h.table,h.valueBase,h.frontier,h.peak,
    h.values,h.products,h.denominators,h.memory,h.indices,h.reals,h.clock⟩

end NLAFFTClientResolventQuerySmallCaller
