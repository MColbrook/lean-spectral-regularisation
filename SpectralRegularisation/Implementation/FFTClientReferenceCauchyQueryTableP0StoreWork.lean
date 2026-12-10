module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryTableP0StoreWork; original source SHA256
9713e0a28b69be10f630a2483461821b0e864b94fefcd86a46f6154758a4dca7. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryTableP0ComputeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryTableP0Store
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree NLAFFTClientReferenceCauchyQueryLayout
open NLAFFTClientReferenceCauchyQueryTableProgram NLAFFTClientReferenceCauchyQueryTableCalls
open NLAFFTClientReferenceCauchyQueryTableData NLAFFTClientReferenceCauchyQueryTableMetadata

structure Output (radix n k r queries lambda left right B source ticks : ℕ) (initial final : MachineState) : Prop where
  execution : execute (tableProgram radix) ticks initial=some final
  pc : final.pc=address radix 5
  cache : Cached n k r queries lambda left right B final
  row : final.indices 43602=initial.indices 43602
  column : final.indices 43603=initial.indices 43603
  frontier : final.indices 17=initial.indices 17
  denominator : final.indices 42319=initial.indices 42319
  values : ∀ j,j<samples r → readComplex final.memory (p0Base n k r B) j=readComplex initial.memory source j
  memory : ∀ x,x<p0Base n k r B ∨ p0Base n k r B+2*samples r≤x → final.memory x=initial.memory x
  indices : ∀ i,43900 ≤ i → final.indices i=initial.indices i
  reals : ∀ i,32 ≤ i → final.registers i=initial.registers i
  clock : ticks≤12*samples r+49

theorem store_correct (radix n k r queries lambda left right B source : ℕ)
    (initial : MachineState) (hp : initial.pc=address radix 3)
    (h : Cached n k r queries lambda left right B initial) (hSource : initial.indices 42319=source)
    (hSeparate : p0Base n k r B+2*samples r≤source) :
    ∃ ticks final,Output radix n k r queries lambda left right B source ticks initial final := by
  let u:=prepared radix 3 4 copyAssignments initial
  have hSetup : execute (tableProgram radix) 7 initial=some u := by
    simpa only [copy_length] using setup_execution radix 3 4 copyAssignments (by decide) rfl initial hp
  have hU : Cached n k r queries lambda left right B u:=cached_prepared radix 3 4 n k r queries lambda left right B initial h
    copyAssignments (Or.inr (Or.inl rfl))
  have hUMemory : u.memory=initial.memory:=prepared_memory radix 3 4 copyAssignments initial
  have hUReals : u.registers=initial.registers:=prepared_reals radix 3 4 copyAssignments initial
  have hInitial0 : Cached n k r queries lambda left right B {initial with pc:=0}:=
    cached_transfer n k r queries lambda left right B initial _ h (fun _ _=>rfl)
  obtain ⟨hR,hC,hSS,hDS,hS,hO⟩:=copy_values n k r queries lambda left right B source {initial with pc:=0} hInitial0 hSource
  have uR : u.indices 0=1 := by rw [prepared_index];exact hR
  have uC : u.indices 1=samples r := by rw [prepared_index];exact hC
  have uSS : u.indices 2=samples r := by rw [prepared_index];exact hSS
  have uDS : u.indices 3=samples r := by rw [prepared_index];exact hDS
  have uS : u.indices 15=source := by rw [prepared_index];exact hS
  have uO : u.indices 16=p0Base n k r B := by rw [prepared_index];exact hO
  obtain ⟨tc,raw,hRun,hHalt,_hPc,hClock,hCopied,_hCount,_hCols,_hOutput,_hEnd,hMemory,hIndex,hReal⟩:=
    NLAStridedRowCopyExecution.rowCopyProgram_correct 1 (samples r) (samples r) (samples r) source (p0Base n k r B)
      {u with pc:=0} rfl uR uC uSS uDS uS uO le_rfl le_rfl
      (Or.inr (by simpa only [Nat.one_mul] using hSeparate))
  let final:=callResult radix 4 5 raw
  have hCall : execute (tableProgram radix) (tc+1) u=some final :=
    execute_call radix 4 5 NLAStridedRowCopyProgram.rowCopyProgram (by decide) rfl u raw rfl tc hRun hHalt
  have hFinal : Cached n k r queries lambda left right B final := by
    apply cached_high_transfer n k r queries lambda left right B u final hU
    intro i hi
    exact hIndex i (by omega)
  have hCopy : NLAStridedRowCopyData.Copied initial.memory raw.memory (samples r) (samples r)
      source (p0Base n k r B) 1 (samples r) := by
    change NLAStridedRowCopyData.Copied u.memory raw.memory (samples r) (samples r)
      source (p0Base n k r B) 1 (samples r) at hCopied
    rwa [hUMemory] at hCopied
  refine ⟨7+(tc+1),final,?_,rfl,hFinal,?_,?_,?_,?_,?_,?_,?_,?_,by omega⟩
  · rw [execute_add,hSetup,Option.bind_some];exact hCall
  · exact (hIndex 43602 (by decide)).trans
      (argument_high radix 3 4 copyAssignments initial (Or.inr rfl) 43602 (by decide))
  · exact (hIndex 43603 (by decide)).trans
      (argument_high radix 3 4 copyAssignments initial (Or.inr rfl) 43603 (by decide))
  · change raw.indices 17=initial.indices 17
    exact (rowCopy_frontier tc {u with pc:=0} raw hRun).trans
      (prepared_high radix 3 4 copyAssignments initial 17 (by simp [copyAssignments,destination]))
  · exact (hIndex 42319 (by decide)).trans
      (prepared_high radix 3 4 copyAssignments initial 42319 (by simp [copyAssignments,destination]))
  · intro j hj
    change readComplex raw.memory (p0Base n k r B) j=readComplex initial.memory source j
    have hw:=NLAFFTClientReferenceCauchyQueryScalarEntry.copied_complex initial.memory raw.memory
      1 (samples r) (samples r) (samples r) source (p0Base n k r B) 0 j hCopy (by decide) hj
    simpa only [Nat.zero_mul,Nat.zero_add] using hw
  · intro x hx
    exact (hMemory x (by simpa only [Nat.one_mul] using hx)).trans (congrFun hUMemory x)
  · intro i hi
    exact (hIndex i (by omega)).trans
      (setting_high radix 3 4 copyAssignments initial (Or.inr (Or.inr (Or.inl rfl))) i hi)
  · intro i hi
    exact (hReal i hi).trans (congrFun hUReals i)

end NLAFFTClientReferenceCauchyQueryTableP0Store
