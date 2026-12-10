module

/- Attributed source port of CauchyDenseOutputStagesWork; original pinned source SHA256 2b28fae3c22ef3e72740264759bcd9f3f016a26613d6416a77b00dcef14ac31f. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseProgramWork
public import SpectralRegularisation.Implementation.CauchyDenseDomainWork
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseWordFrameWork

@[expose] public section

namespace NLAFFTClientCauchyDenseOutputStages
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLACauchyDenseLayout NLACauchyDenseSetup NLAFFTClientCauchyDenseArguments NLACauchyDenseStageExecution NLACauchyDenseDomain
open NLAFFTClientCauchyDenseWordFrame

def quotientProgram : Program := configuredProgram quotientArguments NLACauchyQuotientBatchProgram.batchProgram

theorem quotientProgram_correct (n w r a b U V B output base : ℕ) (s : MachineState)
 (hp : s.pc=0) (h : Cached n w r a b U V B output base s)
 (hs : SourcesBefore n w r a b U V B output base)
 (hNonzero : ∀ i,i<n → NLAPolynomialDegree.readComplex s.memory (denominatorValues n w r base) i≠0) :
 ∃ ticks t,execute quotientProgram ticks s=some t ∧ Halted quotientProgram t ∧
 Cached n w r a b U V B output base t ∧ ticks ≤ 7+NLACauchyQuotientBatchClock.batchClock r n ∧
 (∀ row,row<r → ∀ i,i<n → NLAPolynomialDegree.readComplex t.memory (quotientValues n w r base) (row*n+i)=
  NLAPolynomialDegree.readComplex s.memory (remainderValues n w r base) (row*n+i)/
  NLAPolynomialDegree.readComplex s.memory (denominatorValues n w r base) i) ∧
 (∀ x,(x<quotientValues n w r base ∨ quotientValues n w r base+r*(2*n) ≤ x) → t.memory x=s.memory x) ∧
 (∀ i,51000 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
 let m:=run quotientArguments s
 have ham : quotientArguments∈argumentLists := by simp [argumentLists]
 have cm : Cached n w r a b U V B output base m:=arguments_cached quotientArguments ham n w r a b U V B output base s h
 obtain ⟨m0,m1,m15,m16,m17,m18⟩:=quotientArguments_values n w r a b U V B output base s h
 obtain ⟨hSource,hDen⟩:=quotient_domain n w r a b U V B output base hs
 obtain ⟨ticks,t,he,hh,_pc,ht,_r,_n,_o,_end,hw,hm,hi,hr⟩:=
  NLAFFTClientCauchyQuotientBatchLoop.batchProgram_correct r n (denominatorValues n w r base) (remainderValues n w r base)
   (quotientValues n w r base) (stageArena n w r base) {m with pc:=0} rfl m0 m1 m15 m16 m17 m18 hSource hDen
   (by intro i hi;simpa only [m,run_memory] using hNonzero i hi)
 have ct : Cached n w r a b U V B output base t:=cached_transfer n w r a b U V B output base m t cm (fun i hi2=>hi i (by omega))
 let z:=relocateState (program quotientArguments).length t
 have cz : Cached n w r a b U V B output base z:=cached_transfer n w r a b U V B output base t z ct (fun _ _=>rfl)
 have heAll:=configured_execute quotientArguments NLACauchyQuotientBatchProgram.batchProgram s t hp ticks he
 have hhAll:=configured_halted quotientArguments NLACauchyQuotientBatchProgram.batchProgram t hh
 refine ⟨6+1+ticks,z,heAll,hhAll,cz,?_,?_,?_,?_,?_⟩
 · omega
 · intro row hrow i hi2
   simpa only [z,relocated_memory,m,run_memory,NLAFFTClientCauchyQuotientBatchInvariant.rowQuotient,NLAFFTClientCauchyQuotientBatchInvariant.rowValues] using hw row hrow i hi2
 · intro x hx
   simpa only [z,relocated_memory,m,run_memory] using hm x hx
 · intro i hi2
   exact (hi i (by omega)).trans (arguments_high quotientArguments ham s i (by omega))
 · intro i hi2
   simpa only [z,relocated_reals,m,run_reals] using hr i (by omega)

def outputProgram : Program := configuredProgram outputArguments NLAOrdinaryRectangularTransposeProgram.transposeProgram

theorem outputProgram_correct (n w r a b U V B output base : ℕ) (s : MachineState)
 (hp : s.pc=0) (h : Cached n w r a b U V B output base s)
 (hs : SourcesBefore n w r a b U V B output base) :
 ∃ ticks t,execute outputProgram ticks s=some t ∧ Halted outputProgram t ∧
 Cached n w r a b U V B output base t ∧ ticks ≤ 5+NLAOrdinaryRectangularTransposeProgram.transposeClock r n ∧
 (∀ i,i<n → ∀ j,j<r → NLAPolynomialDegree.readComplex t.memory output (r*i+j)=
  NLAPolynomialDegree.readComplex s.memory (quotientValues n w r base) (n*j+i)) ∧
 (∀ x,(x<output ∨ output+2*r*n ≤ x) → t.memory x=s.memory x) ∧
 (∀ i,51000 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
 let m:=run outputArguments s
 have ham : outputArguments∈argumentLists := by simp [argumentLists]
 have cm : Cached n w r a b U V B output base m:=arguments_cached outputArguments ham n w r a b U V B output base s h
 obtain ⟨m0,m1,m15,m16⟩:=outputArguments_values n w r a b U V B output base s h
 have hi : NLAOrdinaryRectangularTransposeData.Inputs r n (quotientValues n w r base) output {m with pc:=0} := ⟨m0,m1,m15,m16⟩
 obtain ⟨ticks,t,he,hh,_pc,ht,_r,_n,_o,_end,hw,hm,hindices,hreals⟩:=
  NLAOrdinaryRectangularTransposeExecution.transposeProgram_correct r n (quotientValues n w r base) output
   (Or.inl (final_transpose_domain n w r a b U V B output base hs)) {m with pc:=0} rfl hi
 have ct : Cached n w r a b U V B output base t:=cached_transfer n w r a b U V B output base m t cm (fun i hi2=>hindices i (by omega))
 let z:=relocateState (program outputArguments).length t
 have cz : Cached n w r a b U V B output base z:=cached_transfer n w r a b U V B output base t z ct (fun _ _=>rfl)
 have heAll:=configured_execute outputArguments NLAOrdinaryRectangularTransposeProgram.transposeProgram s t hp ticks he
 have hhAll:=configured_halted outputArguments NLAOrdinaryRectangularTransposeProgram.transposeProgram t hh
 refine ⟨4+1+ticks,z,heAll,hhAll,cz,?_,?_,?_,?_,?_⟩
 · omega
 · intro i hi2 j hj
   simpa only [z,relocated_memory,m,run_memory,gather_complexWord] using hw i hi2 j hj
 · intro x hx
   simpa only [z,relocated_memory,m,run_memory] using hm x hx
 · intro i hi2
   exact (hindices i (by omega)).trans (arguments_high outputArguments ham s i (by omega))
 · intro i hi2
   simpa only [z,relocated_reals,m,run_reals] using hreals i (by omega)

end NLAFFTClientCauchyDenseOutputStages
