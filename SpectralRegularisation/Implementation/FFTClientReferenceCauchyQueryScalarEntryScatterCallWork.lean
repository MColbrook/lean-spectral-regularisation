module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryScalarEntryScatterCallWork; original source SHA256
381f663dcfe1f37735e93e8e542759c3748fcba8a3d21fe27f1deace3ce9c607. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryScalarEntryEvaluationWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryScalarEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree NLAFFTClientReferenceCauchyQueryLayout

structure ScatterOutput (radix next n k r row column lambda left right B values ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (scalarEntryProgram radix) ticks initial=some final
  pc : final.pc=address radix next
  geometry : Geometry n k r row column lambda left right B final
  words : ∀ j,j<samples r →
    readComplex final.memory B (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j)=
      (if row=column then 1 else 0)-readComplex initial.memory values j
  sparseFrame : ∀ x,(∀ j,j<samples r →
    x≠B+2*NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j ∧
    x≠B+2*NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j+1) →
    final.memory x=initial.memory x
  indices : ∀ i,43700 ≤ i → final.indices i=initial.indices i
  lowIndices : ∀ i,i<43000 → final.indices i=initial.indices i
  reals : ∀ i,32 ≤ i → final.registers i=initial.registers i
  clock : ticks≤19*samples r+18

theorem scatter_call_correct (radix setupBlock callBlock next n k r row column lambda left right B values : ℕ)
    (assignments : List Assignment)
    (hAssignments : assignments=firstScatterAssignments ∨ assignments=secondScatterAssignments)
    (hSetupBlock : setupBlock<14) (hCallBlock : callBlock<14)
    (hSetupCode : block radix setupBlock=call radix setupBlock callBlock (program assignments))
    (hCallCode : block radix callBlock=call radix callBlock next NLAReferenceCauchyPencilEntry.entryProgram)
    (initial : MachineState) (hp : initial.pc=address radix setupBlock)
    (h : Geometry n k r row column lambda left right B initial)
    (hRow : row<k) (hColumn : column<k)
    (hSeparate : values+2*samples r≤B ∨ B+2*samples r*k*k≤values)
    (hArgs : let t:=run assignments {initial with pc:=0}
      t.indices 43000=samples r ∧ t.indices 43001=k ∧ t.indices 43002=row ∧
      t.indices 43003=column ∧ t.indices 43004=values ∧ t.indices 43005=B) :
    ∃ ticks final,ScatterOutput radix next n k r row column lambda left right B values ticks initial final := by
  let u:=prepared radix setupBlock callBlock assignments initial
  have hLen : assignments.length=6 := by rcases hAssignments with rfl|rfl <;> rfl
  have hSetup : execute (scalarEntryProgram radix) 7 initial=some u := by
    simpa only [hLen] using setup_execution radix setupBlock callBlock assignments hSetupBlock hSetupCode initial hp
  have hUMemory : u.memory=initial.memory:=prepared_memory radix setupBlock callBlock assignments initial
  have hUReals : u.registers=initial.registers:=prepared_reals radix setupBlock callBlock assignments initial
  have hG : Geometry n k r row column lambda left right B u:=geometry_prepared radix setupBlock callBlock
    n k r row column lambda left right B initial h assignments (by
      rcases hAssignments with hA|hA
      · exact Or.inr (Or.inr (Or.inr (Or.inl hA)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hA)))))
  obtain ⟨hN,hK,hR,hC,hV,hT⟩:=hArgs
  have uN : u.indices 43000=samples r := by rw [prepared_index];exact hN
  have uK : u.indices 43001=k := by rw [prepared_index];exact hK
  have uR : u.indices 43002=row := by rw [prepared_index];exact hR
  have uC : u.indices 43003=column := by rw [prepared_index];exact hC
  have uV : u.indices 43004=values := by rw [prepared_index];exact hV
  have uT : u.indices 43005=B := by rw [prepared_index];exact hT
  obtain ⟨tc,raw,hRun,hHalt,hClock,hPost⟩:=NLAReferenceCauchyPencilEntry.entryStandalone
    (samples r) k row column values B {u with pc:=0} rfl uN uK uR uC uV uT
      (Or.inr ⟨hRow,hColumn⟩) hSeparate
  let final:=callResult radix callBlock next raw
  have hCall : execute (scalarEntryProgram radix) (tc+1) u=some final :=
    execute_call radix callBlock next NLAReferenceCauchyPencilEntry.entryProgram hCallBlock hCallCode u raw rfl tc hRun hHalt
  have hGF : Geometry n k r row column lambda left right B final := by
    apply geometry_transfer n k r row column lambda left right B u final hG
    intro i hi
    exact hPost.2.2.2.2.1 i (by simp [geometryAddresses] at hi;omega)
  refine ⟨7+(tc+1),final,?_,rfl,hGF,?_,?_,?_,?_,?_,by omega⟩
  · rw [execute_add,hSetup,Option.bind_some];exact hCall
  · intro j hj
    change readComplex raw.memory B _=_
    have hv:=hPost.2.1 j hj
    change readComplex raw.memory B _=(if row=column then 1 else 0)-readComplex u.memory values j at hv
    rwa [hUMemory] at hv
  · intro x hx
    exact (hPost.2.2.1 x hx).trans (congrFun hUMemory x)
  · intro i hi
    apply (hPost.2.2.2.2.1 i (by omega)).trans
    change u.indices i=initial.indices i
    apply prepared_high
    intro a ha
    have hd : ∀ a∈assignments,destination a<43700 := by
      rcases hAssignments with rfl|rfl <;> simp [firstScatterAssignments,secondScatterAssignments,destination]
    have hda:=hd a ha
    omega
  · intro i hi
    apply (hPost.2.2.2.1 i (by omega)).trans
    change u.indices i=initial.indices i
    apply prepared_high
    intro a ha
    have hd : ∀ a∈assignments,43000≤destination a := by
      rcases hAssignments with rfl|rfl <;> simp [firstScatterAssignments,secondScatterAssignments,destination]
    have hda:=hd a ha
    omega
  · intro i hi
    exact (hPost.2.2.2.2.2 i (by omega)).trans (congrFun hUReals i)

end NLAFFTClientReferenceCauchyQueryScalarEntry
