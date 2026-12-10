module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryCofactorCallerWork; original source SHA256
ead30298880d85348b48ed74026d9ed4359c7fb90185fe2e6cabf537f45cf8bd. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryCofactorCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientReferenceCauchyQueryLayout NLAFFTClientResolventQueryProductFrames
open NLAFFTClientResolventQueryProductAlgebra NLAGeneralRectangularProductWords
open NLAFFTClientResolventQueryCofactorGeometry NLAFFTClientResolventQueryCofactorMeaning NLAFFTClientResolventQueryCofactorFrames
open NLAFFTClientResolventQueryCofactorProgram NLAFFTClientResolventQueryCofactorCalls NLAFFTClientResolventQueryCofactorTailFrames

structure CallerOutput (before after : Program) (stop : Instruction) (onLeft : Bool) (radix n k p count queries lambda K L R B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (embedProgram before (cofactorProgram onLeft radix) after stop) ticks initial=some final
  target : (embedProgram before (cofactorProgram onLeft radix) after stop)[final.pc]?=some stop
  returned : NLAFFTClientResolventQueryCofactorReturn.Returned onLeft radix n k count B final
  selected : ∀node,node<count → SelectedVectors onLeft n k p count queries lambda K L R node
    (vectorBase onLeft radix n k count B) initial.memory final.memory
  smallMatrices : ∀row,row<k → ∀col,col<k → ∀j,j<count →
    readComplex final.memory (productEnd n k B) (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row col j)=
      (if row=col then 1 else 0)-pencilValue onLeft n k p queries lambda K L R row col j initial.memory
  products : ∀row,row<NLAFFTClientResolventQueryProductProgram.productRows onLeft n k →
    ∀col,col<NLAFFTClientResolventQueryProductProgram.productCols onLeft n k →
    readComplex final.memory B (row*NLAFFTClientResolventQueryProductProgram.productCols onLeft n k+col)=
      entryValue initial.memory (NLAFFTClientResolventQueryProductProgram.productCols onLeft n k) p K L row col
  denominators : ∀j,j<count → readComplex final.memory (p0Base n k count (productEnd n k B)) j=
    (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex initial.memory lambda)).eval
      (readComplex initial.memory queries j)
  memory : ∀x,x<B ∨ finalEnd onLeft radix n k count B ≤ x → final.memory x=initial.memory x
  indices : ∀i,56600 ≤ i → final.indices i=initial.indices i
  reals : ∀i,41 ≤ i → final.registers i=initial.registers i
  clock : ticks ≤ NLAFFTClientResolventQueryCofactorProgram.clock onLeft radix n k p count queries

theorem cofactorProgram_in_caller (before after : Program) (stop : Instruction) (onLeft : Bool) (radix n k p count queries lambda K L R B : ℕ)
    (hRadix : 32 ≤ radix) (s : MachineState) (hp : s.pc=before.length)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hinner : s.indices 47608=p) (hcount : s.indices 47609=count) (hqueries : s.indices 47610=queries)
    (hLambda : lambda+2*n ≤ B) (hKs : K+2*NLAFFTClientResolventQueryProductProgram.productRows onLeft n k*p ≤ B)
    (hLs : L+2*p*NLAFFTClientResolventQueryProductProgram.productCols onLeft n k ≤ B) (hRs : R+2*n*k ≤ B)
    (hQueries : queries+2*count ≤ B)
    (hAway : ∀j,j<count → ∀i,i<n → readComplex s.memory queries j≠readComplex s.memory lambda i) :
    ∃ticks final,CallerOutput before after stop onLeft radix n k p count queries lambda K L R B ticks s final := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨ticks,final,h⟩:=NLAFFTClientResolventQueryCofactorRoot.cofactorProgram_correct onLeft radix n k p count
    queries lambda K L R B hRadix initial rfl hn hk hlambda hK hL hR hB hinner hcount hqueries
    hLambda hKs hLs hRs hQueries hAway
  have hs : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have he:=embedProgram_execute before (cofactorProgram onLeft radix) after stop ticks initial final h.execution
  rw [hs] at he
  refine ⟨ticks,relocateState before.length final,he,
    embedProgram_halt_target before (cofactorProgram onLeft radix) after stop final h.halted,
    ?_,h.selected,h.smallMatrices,h.products,h.denominators,h.memory,h.indices,h.reals,h.clock⟩
  exact ⟨h.returned.rows,h.returned.columns,h.returned.output,h.returned.vectorEnd,
    h.returned.fullEnd,h.returned.peak,h.returned.scratchStart⟩

end NLAFFTClientResolventQueryCofactorCaller
