module

/- Attributed source port of CauchyDenseRemainderCopyWork; original pinned source SHA256 dc5b0af253e7a2ca05bd41cee1c2b9c726d5263a3c8fb49b8162daeeb6009132. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseRemainderStageWork
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseWordFrameWork

@[expose] public section

namespace NLAFFTClientCauchyDenseRemainderCopy
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLACauchyDenseLayout NLACauchyDenseSetup NLAFFTClientCauchyDenseArguments NLACauchyDenseStageExecution NLACauchyDenseDomain
open NLAFFTClientCauchyDenseProgram NLAFFTClientBatchedGeneralQRemainderData NLAFFTClientBatchedGeneralQRemainderPrefix

def downProgram : Program := configuredProgram copyDownArguments copyWordsProgram

theorem output_after_arena (n w r base : ℕ) : stageArena n w r base ≤
 NLAFFTClientBatchedGeneralQRemainderExecution.outputBase (remainderLayout n w r base) := by
 let L:=remainderLayout n w r base
 have h : L.base ≤ quotientBase L := NLAFFTClientBatchedGeneralQRemainderPlacement.quotient_base_after_input L
 change L.base ≤ NLAFFTClientBatchedGeneralQRemainderExecution.outputBase L
 dsimp only [NLAFFTClientBatchedGeneralQRemainderExecution.outputBase,resultBase,secondBase,firstBase,
  paddedQuotient,paddedModulus,paddedRight,commonBase,quotientEnd]
 omega

theorem down_cached (n w r a b U V B output base : ℕ) (s : MachineState)
 (h : Cached n w r a b U V B output base s) : Cached n w r a b U V B output base (run copyDownArguments s) := by
 constructor <;> simp [copyDownArguments,run,applyAssignment,destination,value,h.count,h.width,h.rhsCount,h.aBase,h.bBase,h.UBase,h.VBase,h.BBase,h.outputBase,h.base_eq,h.uTransposed,h.bTransposed,h.left,h.right,h.rhs,h.Q,h.coefficients,h.values,h.denominators,h.quotients,h.arena,h.zero,h.one,h.two]

theorem down_values (n w r a b U V B output base S source : ℕ) (s : MachineState)
 (h : Cached n w r a b U V B output base s) (hS : s.indices 2=S) (hSource : s.indices 15=source) :
 (run copyDownArguments s).indices 0=2*(r*S) ∧ (run copyDownArguments s).indices 15=source ∧
 (run copyDownArguments s).indices 16=remainderCoefficients n w r base ∧
 (run copyDownArguments s).indices 50031=S := by
 simp [copyDownArguments,run,applyAssignment,destination,value,h.rhsCount,h.coefficients,h.zero,h.two,hS,hSource,Nat.mul_comm]

theorem down_high (s : MachineState) (i : ℕ) (hi : 51000 ≤ i) :
 (run copyDownArguments s).indices i=s.indices i := by
 apply run_index_outside
 intro a ha
 have hd : ∀ x∈copyDownArguments,destination x<51000 := by simp [copyDownArguments,destination]
 have h:=hd a ha
 omega

theorem downProgram_correct (n w r a b U V B output base S source : ℕ) (s : MachineState)
 (hp : s.pc=0) (h : Cached n w r a b U V B output base s)
 (hS : s.indices 2=S) (hSource : s.indices 15=source) (hCount : S ≤ 2*n)
 (hSourceAfter : stageArena n w r base ≤ source) :
 ∃ ticks t,execute downProgram ticks s=some t ∧ Halted downProgram t ∧
 Cached n w r a b U V B output base t ∧ ticks ≤ 12*r*S+11 ∧ t.indices 50031=S ∧
 (∀ i,i<r*S → NLAPolynomialDegree.readComplex t.memory (remainderCoefficients n w r base) i=
  NLAPolynomialDegree.readComplex s.memory source i) ∧
 (∀ x,(x<remainderCoefficients n w r base ∨ remainderCoefficients n w r base+2*(r*S) ≤ x) → t.memory x=s.memory x) ∧
 (∀ i,51000 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
 let m:=run copyDownArguments s
 have cm : Cached n w r a b U V B output base m:=down_cached n w r a b U V B output base s h
 obtain ⟨m0,m15,m16,mS⟩:=down_values n w r a b U V B output base S source s h hS hSource
 have hsep : remainderCoefficients n w r base+2*(r*S) ≤ source := by
  have h:=copy_down_separated n w r base S source hCount hSourceAfter
  nlinarith
 obtain ⟨ticks,t,he,hh,hw,hm,_n,hi,ht⟩:=copyWordsProgram_correct (2*(r*S)) source (remainderCoefficients n w r base)
  {m with pc:=0} rfl m0 m15 m16 (Or.inl hsep)
 have hr:=NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 32 ticks {m with pc:=0} t
  NLAFFTClientPolynomialArrayInterpolationCopy.copy_real_writes he
 have ct : Cached n w r a b U V B output base t:=cached_transfer n w r a b U V B output base m t cm (fun i hi2=>hi i (by omega))
 let z:=relocateState (program copyDownArguments).length t
 have cz : Cached n w r a b U V B output base z:=cached_transfer n w r a b U V B output base t z ct (fun _ _=>rfl)
 have heAll:=configured_execute copyDownArguments copyWordsProgram s t hp ticks he
 have hhAll:=configured_halted copyDownArguments copyWordsProgram t hh
 refine ⟨4+1+ticks,z,heAll,hhAll,cz,?_,?_,?_,?_,?_,?_⟩
 · nlinarith
 · exact (hi 50031 (by decide)).trans mS
 · intro i hi2
   have hcopy : ∀ j,j<2*(r*S) → t.memory (remainderCoefficients n w r base+j)=s.memory (source+j) := by
    intro j hj
    simpa only [m,run_memory] using hw j hj
   exact NLAFFTClientCauchyDenseWordFrame.copied_word s.memory t.memory source (remainderCoefficients n w r base) (r*S) i hcopy hi2
 · intro x hx
   simpa only [z,relocated_memory,m,run_memory] using hm x hx
 · intro i hi2
   exact (hi i (by omega)).trans (down_high s i hi2)
 · intro i hi2
   simpa only [z,relocated_reals,m,run_reals] using hr i hi2

end NLAFFTClientCauchyDenseRemainderCopy
