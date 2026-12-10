module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryScalarEntryRightWork; original source SHA256
2f99a6cbd3814e0a8a69b37cff818a1501133b7291aebf31a3ad039dff6bc24d. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryScalarEntryLeftWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryScalarEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree NLAFFTClientReferenceCauchyQueryLayout

structure RightOutput (radix n k r row column lambda left right B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (scalarEntryProgram radix) ticks initial=some final
  pc : final.pc=address radix 5
  geometry : Geometry n k r row column lambda left right B final
  words : ∀ i,i<n → readComplex final.memory (gatherRight n k r B) i=
    readComplex initial.memory right (i*k+column)
  memory : ∀ x,x<gatherRight n k r B ∨ gatherRight n k r B+2*n≤x → final.memory x=initial.memory x
  indices : ∀ i,43700 ≤ i → final.indices i=initial.indices i
  reals : ∀ i,32 ≤ i → final.registers i=initial.registers i
  clock : ticks≤28*n+34

theorem right_correct (radix n k r row column lambda left right B : ℕ)
    (initial : MachineState) (hp : initial.pc=address radix 3)
    (h : Geometry n k r row column lambda left right B initial)
    (hColumn : column<k) (hRight : right+2*n*k≤B) :
    ∃ ticks final,RightOutput radix n k r row column lambda left right B ticks initial final := by
  let u:=prepared radix 3 4 rightAssignments initial
  have hSetup : execute (scalarEntryProgram radix) 8 initial=some u :=
    setup_execution radix 3 4 rightAssignments (by decide) rfl initial hp
  have hUMemory : u.memory=initial.memory:=prepared_memory radix 3 4 rightAssignments initial
  have hUReals : u.registers=initial.registers:=prepared_reals radix 3 4 rightAssignments initial
  have hG : Geometry n k r row column lambda left right B u:=geometry_prepared radix 3 4
    n k r row column lambda left right B initial h rightAssignments (Or.inr (Or.inl rfl))
  have hInitial0 : Geometry n k r row column lambda left right B {initial with pc:=0}:=
    geometry_transfer n k r row column lambda left right B initial _ h (fun _ _=>rfl)
  obtain ⟨hR,hC,hSS,hDS,hS,hO⟩:=right_values n k r row column lambda left right B {initial with pc:=0} hInitial0
  have uR : u.indices 0=n := by rw [prepared_index];exact hR
  have uC : u.indices 1=1 := by rw [prepared_index];exact hC
  have uSS : u.indices 2=k := by rw [prepared_index];exact hSS
  have uDS : u.indices 3=1 := by rw [prepared_index];exact hDS
  have uS : u.indices 15=right+2*column := by rw [prepared_index];exact hS
  have uO : u.indices 16=gatherRight n k r B := by rw [prepared_index];exact hO
  have hSeparate : right+2*column+n*(2*k)≤gatherRight n k r B := by
    have hh:=right_column_gather_separation n k r B right column hRight hColumn
    nlinarith only [hh]
  obtain ⟨tc,raw,hRun,hHalt,_hPc,hClock,hCopied,_hCount,_hCols,_hOutput,_hEnd,hMemory,hIndex,hReal⟩:=
    NLAStridedRowCopyExecution.rowCopyProgram_correct n 1 k 1 (right+2*column) (gatherRight n k r B)
      {u with pc:=0} rfl uR uC uSS uDS uS uO (by omega) le_rfl (Or.inl hSeparate)
  let final:=callResult radix 4 5 raw
  have hCall : execute (scalarEntryProgram radix) (tc+1) u=some final :=
    execute_call radix 4 5 NLAStridedRowCopyProgram.rowCopyProgram (by decide) rfl u raw rfl tc hRun hHalt
  have hGF : Geometry n k r row column lambda left right B final := by
    apply geometry_transfer n k r row column lambda left right B u final hG
    intro i hi
    exact hIndex i (by simp [geometryAddresses] at hi;omega)
  have hCopy : NLAStridedRowCopyData.Copied initial.memory raw.memory k 1
      (right+2*column) (gatherRight n k r B) n 1 := by
    change NLAStridedRowCopyData.Copied u.memory raw.memory k 1
      (right+2*column) (gatherRight n k r B) n 1 at hCopied
    rwa [hUMemory] at hCopied
  refine ⟨8+(tc+1),final,?_,rfl,hGF,?_,?_,?_,?_,by omega⟩
  · rw [execute_add,hSetup,Option.bind_some];exact hCall
  · intro i hi
    change readComplex raw.memory (gatherRight n k r B) i=readComplex initial.memory right (i*k+column)
    have hw:=copied_complex initial.memory raw.memory n 1 k 1 (right+2*column)
      (gatherRight n k r B) i 0 hCopy hi (by decide)
    simpa only [Nat.mul_one,Nat.add_zero,complex_source_shift,Nat.add_comm] using hw
  · intro x hx
    exact (hMemory x (by simpa only [Nat.mul_one,Nat.mul_comm] using hx)).trans (congrFun hUMemory x)
  · intro i hi
    apply (hIndex i (by omega)).trans
    change u.indices i=initial.indices i
    apply prepared_high
    intro a ha
    have hd : ∀ a∈rightAssignments,destination a<43700:=by simp [rightAssignments,destination]
    have hda:=hd a ha
    omega
  · intro i hi
    exact (hReal i hi).trans (congrFun hUReals i)

end NLAFFTClientReferenceCauchyQueryScalarEntry
