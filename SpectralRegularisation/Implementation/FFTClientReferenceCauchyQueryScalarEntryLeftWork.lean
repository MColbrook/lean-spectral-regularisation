module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryScalarEntryLeftWork; original source SHA256
6183ad73c7597c13ab2cb60a47f7b71d6f24dc955da02214c5c66ba39f9bb800. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryScalarEntryWordWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryScalarEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree NLAFFTClientReferenceCauchyQueryLayout

structure LeftOutput (radix n k r row column lambda left right B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (scalarEntryProgram radix) ticks initial=some final
  pc : final.pc=address radix 3
  geometry : Geometry n k r row column lambda left right B final
  words : ∀ i,i<n → readComplex final.memory (gatherLeft n k r B) i=
    readComplex initial.memory left (row*n+i)
  memory : ∀ x,x<gatherLeft n k r B ∨ gatherLeft n k r B+2*n≤x → final.memory x=initial.memory x
  indices : ∀ i,43700 ≤ i → final.indices i=initial.indices i
  reals : ∀ i,32 ≤ i → final.registers i=initial.registers i
  clock : ticks≤12*n+51

theorem left_correct (radix n k r row column lambda left right B : ℕ)
    (initial : MachineState) (hp : initial.pc=address radix 1)
    (h : Geometry n k r row column lambda left right B initial)
    (hRow : row<k) (hLeft : left+2*k*n≤B) :
    ∃ ticks final,LeftOutput radix n k r row column lambda left right B ticks initial final := by
  let u:=prepared radix 1 2 leftAssignments initial
  have hSetup : execute (scalarEntryProgram radix) 9 initial=some u :=
    setup_execution radix 1 2 leftAssignments (by decide) rfl initial hp
  have hUMemory : u.memory=initial.memory:=prepared_memory radix 1 2 leftAssignments initial
  have hUReals : u.registers=initial.registers:=prepared_reals radix 1 2 leftAssignments initial
  have hG : Geometry n k r row column lambda left right B u:=geometry_prepared radix 1 2
    n k r row column lambda left right B initial h leftAssignments (Or.inl rfl)
  have hInitial0 : Geometry n k r row column lambda left right B {initial with pc:=0}:=
    geometry_transfer n k r row column lambda left right B initial _ h (fun _ _=>rfl)
  obtain ⟨hR,hC,hSS,hDS,hS,hO⟩:=left_values n k r row column lambda left right B {initial with pc:=0} hInitial0
  have uR : u.indices 0=1 := by rw [prepared_index];exact hR
  have uC : u.indices 1=n := by rw [prepared_index];exact hC
  have uSS : u.indices 2=n := by rw [prepared_index];exact hSS
  have uDS : u.indices 3=n := by rw [prepared_index];exact hDS
  have uS : u.indices 15=left+2*(row*n) := by rw [prepared_index];exact hS
  have uO : u.indices 16=gatherLeft n k r B := by rw [prepared_index];exact hO
  have hSeparate : left+2*(row*n)+1*(2*n)≤gatherLeft n k r B := by
    have hEnd:=left_row_end n k r row left B hRow hLeft
    have hGap:=gather_after_shift_gap n k r B
    omega
  obtain ⟨tc,raw,hRun,hHalt,_hPc,hClock,hCopied,_hCount,_hCols,_hOutput,_hEnd,hMemory,hIndex,hReal⟩:=
    NLAStridedRowCopyExecution.rowCopyProgram_correct 1 n n n (left+2*(row*n)) (gatherLeft n k r B)
      {u with pc:=0} rfl uR uC uSS uDS uS uO le_rfl le_rfl (Or.inl hSeparate)
  let final:=callResult radix 2 3 raw
  have hCall : execute (scalarEntryProgram radix) (tc+1) u=some final :=
    execute_call radix 2 3 NLAStridedRowCopyProgram.rowCopyProgram (by decide) rfl u raw rfl tc hRun hHalt
  have hGF : Geometry n k r row column lambda left right B final := by
    apply geometry_transfer n k r row column lambda left right B u final hG
    intro i hi
    exact hIndex i (by simp [geometryAddresses] at hi;omega)
  have hCopy : NLAStridedRowCopyData.Copied initial.memory raw.memory n n
      (left+2*(row*n)) (gatherLeft n k r B) 1 n := by
    change NLAStridedRowCopyData.Copied u.memory raw.memory n n
      (left+2*(row*n)) (gatherLeft n k r B) 1 n at hCopied
    rwa [hUMemory] at hCopied
  refine ⟨9+(tc+1),final,?_,rfl,hGF,?_,?_,?_,?_,by omega⟩
  · rw [execute_add,hSetup,Option.bind_some];exact hCall
  · intro i hi
    change readComplex raw.memory (gatherLeft n k r B) i=readComplex initial.memory left (row*n+i)
    have hw:=copied_complex initial.memory raw.memory 1 n n n (left+2*(row*n))
      (gatherLeft n k r B) 0 i hCopy (by decide) hi
    simpa only [Nat.zero_mul,Nat.zero_add,complex_source_shift] using hw
  · intro x hx
    exact (hMemory x (by simpa only [Nat.one_mul] using hx)).trans (congrFun hUMemory x)
  · intro i hi
    apply (hIndex i (by omega)).trans
    change u.indices i=initial.indices i
    apply prepared_high
    intro a ha
    have hd : ∀ a∈leftAssignments,destination a<43700:=by simp [leftAssignments,destination]
    have hda:=hd a ha
    omega
  · intro i hi
    exact (hReal i hi).trans (congrFun hUReals i)

end NLAFFTClientReferenceCauchyQueryScalarEntry
