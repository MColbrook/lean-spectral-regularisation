module

public import SpectralRegularisation.Implementation.ReferenceCauchyPencilScalarEntryGatherWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAReferenceCauchyPencilScalarEntry
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAReferenceCauchyPencilLayout

structure RoundTripOutput (radix n k row column lambda left right B values ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (scalarEntryProgram radix) ticks initial=some final
  halted : Halted (scalarEntryProgram radix) final
  geometry : Geometry n k row column lambda left right B final
  words : ∀ j,j<samples n →
    readComplex final.memory B (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j)=
      readComplex initial.memory values j
  sparseFrame : ∀ x,(∀ j,j<samples n →
    x≠B+2*NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j ∧
    x≠B+2*NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j+1) →
    (x<scratch n k B ∨ scratch n k B+2*samples n≤x) → final.memory x=initial.memory x
  memory : ∀ x,x<B ∨ scratch n k B+2*samples n≤x → final.memory x=initial.memory x
  indices : ∀ i,43700 ≤ i → final.indices i=initial.indices i
  frontier : final.indices 17=initial.indices 17
  denominator : final.indices 42319=initial.indices 42319
  reals : ∀ i,32 ≤ i → final.registers i=initial.registers i
  clock : ticks≤66*samples n+69

theorem roundtrip_correct (radix n k row column lambda left right B values : ℕ)
    (initial : MachineState) (hp : initial.pc=address radix 7)
    (h : Geometry n k row column lambda left right B initial)
    (hRow : row<k) (hColumn : column<k) (hOutput : initial.indices 16=values)
    (hLower : scratch n k B≤values) :
    ∃ ticks final,RoundTripOutput radix n k row column lambda left right B values ticks initial final := by
  obtain ⟨ta,a,ha⟩:=first_scatter_correct radix n k row column lambda left right B values initial hp h hRow hColumn hOutput hLower
  obtain ⟨tb,b,hb⟩:=gather_correct radix n k row column lambda left right B a ha.pc ha.geometry hRow hColumn
  obtain ⟨tc,c,hc⟩:=second_scatter_correct radix n k row column lambda left right B b hb.pc hb.geometry hRow hColumn
  have hSparse : ∀ x,(∀ j,j<samples n →
      x≠B+2*NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j ∧
      x≠B+2*NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j+1) →
      (x<scratch n k B ∨ scratch n k B+2*samples n≤x) → c.memory x=initial.memory x := by
    intro x hx hs
    exact (hc.sparseFrame x hx).trans ((hb.memory x hs).trans (ha.sparseFrame x hx))
  have hFrame : ∀ x,x<B ∨ scratch n k B+2*samples n≤x → c.memory x=initial.memory x := by
    intro x hx
    have hSpan:=matrix_span_before_scratch n k B
    apply hSparse x
    · intro j hj
      have hjb:=NLAReferenceCauchyPencilEntry.matrixEntryIndex_bound (samples n) k row column j hj hRow hColumn
      constructor <;> rcases hx with hx|hx <;> nlinarith only [hSpan,hjb,hx]
    · rcases hx with hh|hh
      · exact Or.inl (by omega)
      · exact Or.inr hh
  refine ⟨ta+(tb+tc),c,?_,program_halted radix c hc.pc,hc.geometry,?_,hSparse,hFrame,?_,?_,?_,?_,by
    have hta:=ha.clock;have htb:=hb.clock;have htc:=hc.clock;omega⟩
  · rw [execute_add,ha.execution,Option.bind_some,execute_add,hb.execution,Option.bind_some]
    exact hc.execution
  · intro j hj
    rw [hc.words j hj,hb.words j hj,ha.words j hj]
    ring
  · intro i hi
    exact (hc.indices i hi).trans ((hb.indices i hi).trans (ha.indices i hi))
  · exact (hc.lowIndices 17 (by decide)).trans (hb.frontier.trans (ha.lowIndices 17 (by decide)))
  · exact (hc.lowIndices 42319 (by decide)).trans (hb.denominator.trans (ha.lowIndices 42319 (by decide)))
  · intro i hi
    exact (hc.reals i hi).trans ((hb.reals i hi).trans (ha.reals i hi))

end NLAReferenceCauchyPencilScalarEntry
