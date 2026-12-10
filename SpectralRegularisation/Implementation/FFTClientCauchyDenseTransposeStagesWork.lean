module

/- Attributed source port of CauchyDenseTransposeStagesWork; original pinned source SHA256 eed04a8bfa93931c1516ca590918e261c725cacb16504348e75a4465d4f145c9. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseArgumentsWork
public import SpectralRegularisation.Implementation.CauchyDenseStageExecutionWork
public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeCallerWork

@[expose] public section

namespace NLAFFTClientCauchyDenseTransposeStages
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAOrdinaryRectangularTransposeProgram NLAOrdinaryRectangularTransposeExecution
open NLAOrdinaryRectangularTransposeData NLAToomStridedGather
open NLACauchyDenseLayout NLACauchyDenseSetup NLAFFTClientCauchyDenseArguments NLACauchyDenseStageExecution

def uTransposeProgram : Program := configuredProgram uTransposeArguments transposeProgram

theorem uTransposeProgram_correct (n w r a b U V B output base : ℕ) (s : MachineState)
 (hp : s.pc=0) (h : NLACauchyDenseSetup.Cached n w r a b U V B output base s)
 (hSource : U+2*n*w ≤ base) :
 ∃ ticks t,execute uTransposeProgram ticks s=some t ∧ Halted uTransposeProgram t ∧
 NLACauchyDenseSetup.Cached n w r a b U V B output base t ∧
 ticks ≤ 5+transposeClock n w ∧
 (∀ c<w,∀ i<n,complexWord t.memory (uTranspose n w r base) (n*c+i)=complexWord s.memory U (w*i+c)) ∧
 (∀ x,(x<uTranspose n w r base ∨ uTranspose n w r base+2*n*w ≤ x) → t.memory x=s.memory x) ∧
 (∀ i,51000  ≤  i → t.indices i=s.indices i) ∧ (∀ i,32  ≤  i → t.registers i=s.registers i) := by
 let m:=run uTransposeArguments s
 have ham : uTransposeArguments ∈ argumentLists := by simp [argumentLists]
 have hm : NLACauchyDenseSetup.Cached n w r a b U V B output base m := arguments_cached uTransposeArguments ham n w r a b U V B output base s h
 obtain ⟨m0,m1,m15,m16⟩:=uTransposeArguments_values n w r a b U V B output base s h
 have hi : Inputs n w U (uTranspose n w r base) {m with pc:=0} := ⟨m0,m1,m15,m16⟩
 obtain ⟨ticks,t,he,hh,_pc,ht,_n,_c,_o,_end,hw,hmemory,hindices,hreals⟩:=
  transposeProgram_correct n w U (uTranspose n w r base) (Or.inr (u_transpose_separated n w r base U hSource)) {m with pc:=0} rfl hi
 have hc : NLACauchyDenseSetup.Cached n w r a b U V B output base t :=
  cached_transfer n w r a b U V B output base m t hm (fun i hi=>hindices i (by omega))
 let z:=relocateState (program uTransposeArguments).length t
 have hz : NLACauchyDenseSetup.Cached n w r a b U V B output base z :=
  cached_transfer n w r a b U V B output base t z hc (fun _ _=>rfl)
 have hx:=configured_execute uTransposeArguments transposeProgram s t hp ticks he
 have hhalt:=configured_halted uTransposeArguments transposeProgram t hh
 refine ⟨4+1+ticks,z,?_,hhalt,hz,?_,?_,?_,?_,?_⟩
 · exact hx
 · omega
 · intro c hc i hi
   simpa only [z,relocated_memory,m,run_memory] using hw c hc i hi
 · intro x hx
   simpa only [z,relocated_memory,m,run_memory] using hmemory x hx
 · intro i hi
   exact (hindices i (by omega)).trans (arguments_high uTransposeArguments ham s i (by omega))
 · intro i hi
   simpa only [z,relocated_reals,m,run_reals] using hreals i (by omega)

def bTransposeProgram : Program := configuredProgram bTransposeArguments transposeProgram

theorem bTransposeProgram_correct (n w r a b U V B output base : ℕ) (s : MachineState)
 (hp : s.pc=0) (h : NLACauchyDenseSetup.Cached n w r a b U V B output base s)
 (hSource : B+2*n*r ≤ base) :
 ∃ ticks t,execute bTransposeProgram ticks s=some t ∧ Halted bTransposeProgram t ∧
 NLACauchyDenseSetup.Cached n w r a b U V B output base t ∧
 ticks ≤ 5+transposeClock n r ∧
 (∀ c<r,∀ i<n,complexWord t.memory (bTranspose n w r base) (n*c+i)=complexWord s.memory B (r*i+c)) ∧
 (∀ x,(x<bTranspose n w r base ∨ bTranspose n w r base+2*n*r ≤ x) → t.memory x=s.memory x) ∧
 (∀ i,51000  ≤  i → t.indices i=s.indices i) ∧ (∀ i,32  ≤  i → t.registers i=s.registers i) := by
 let m:=run bTransposeArguments s
 have ham : bTransposeArguments ∈ argumentLists := by simp [argumentLists]
 have hm : NLACauchyDenseSetup.Cached n w r a b U V B output base m := arguments_cached bTransposeArguments ham n w r a b U V B output base s h
 obtain ⟨m0,m1,m15,m16⟩:=bTransposeArguments_values n w r a b U V B output base s h
 have hi : Inputs n r B (bTranspose n w r base) {m with pc:=0} := ⟨m0,m1,m15,m16⟩
 obtain ⟨ticks,t,he,hh,_pc,ht,_n,_c,_o,_end,hw,hmemory,hindices,hreals⟩:=
  transposeProgram_correct n r B (bTranspose n w r base) (Or.inr (b_transpose_separated n w r base B hSource)) {m with pc:=0} rfl hi
 have hc : NLACauchyDenseSetup.Cached n w r a b U V B output base t :=
  cached_transfer n w r a b U V B output base m t hm (fun i hi=>hindices i (by omega))
 let z:=relocateState (program bTransposeArguments).length t
 have hz : NLACauchyDenseSetup.Cached n w r a b U V B output base z :=
  cached_transfer n w r a b U V B output base t z hc (fun _ _=>rfl)
 have hx:=configured_execute bTransposeArguments transposeProgram s t hp ticks he
 have hhalt:=configured_halted bTransposeArguments transposeProgram t hh
 refine ⟨4+1+ticks,z,?_,hhalt,hz,?_,?_,?_,?_,?_⟩
 · exact hx
 · omega
 · intro c hc i hi
   simpa only [z,relocated_memory,m,run_memory] using hw c hc i hi
 · intro x hx
   simpa only [z,relocated_memory,m,run_memory] using hmemory x hx
 · intro i hi
   exact (hindices i (by omega)).trans (arguments_high bTransposeArguments ham s i (by omega))
 · intro i hi
   simpa only [z,relocated_reals,m,run_reals] using hreals i (by omega)

end NLAFFTClientCauchyDenseTransposeStages
