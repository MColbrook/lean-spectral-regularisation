module

/- Attributed source port of CauchyDenseExecutionWork; original pinned source SHA256 dc7ccc6d8ec3d5e7aa007cb26b40fcb3bce981ec060fed263fa3a48e1c05a32b. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseTailExecutionWork

@[expose] public section

noncomputable section
namespace NLAFFTClientCauchyDenseExecution
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
open NLACauchyDenseSetup NLAFFTClientCauchyDenseArguments NLACauchyDenseDomain NLAFFTClientCauchyDensePreparationData NLAFFTClientCauchyDenseTailData
open NLAFFTClientCauchyDenseCanonicalData NLAPolynomialDegree
variable {q R : ℕ}

theorem wholeProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
 (n w r a b U V B output base : ℕ) (s : MachineState) (hp : s.pc=0)
 (h0 : s.indices 0=n) (h1 : s.indices 1=w) (h2 : s.indices 2=r)
 (ha : s.indices 15=a) (hb : s.indices 16=b) (hU : s.indices 17=U)
 (hV : s.indices 18=V) (hB : s.indices 19=B) (hout : s.indices 20=output) (hbase : s.indices 21=base)
 (hs : SourcesBefore n w r a b U V B output base)
 (hA : Set.InjOn (readComplex s.memory a) (↑(Finset.range n)))
 (hBnodes : Set.InjOn (readComplex s.memory b) (↑(Finset.range n)))
 (hApart : ∀ i j : Fin n,readComplex s.memory a i.val≠readComplex s.memory b j.val) :
 ∃ ticks t,execute (wholeProgram K scheme) ticks s=some t ∧ Halted (wholeProgram K scheme) t ∧
 ticks ≤ wholeClock K q R n w r base ∧ Post n w r a b U V B output base s t := by
 obtain ⟨tp,p,ep,hpEnd,cp,prepared⟩:=NLAFFTClientCauchyDensePreparationExecution.preparationProgram_correct
  K n w r a b U V B output base hK s hp h0 h1 h2 ha hb hU hV hB hout hbase hs hA hBnodes
 have c0 : Cached n w r a b U V B output base {p with pc:=0}:=
  cached_transfer n w r a b U V B output base p _ prepared.cache (fun _ _=>rfl)
 have pp0 : Prepared n w r a b U V B output base s {p with pc:=0}:=
  prepared.transfer n w r a b U V B output base s p _ c0 (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
 obtain ⟨tt,f,ef,hf,ct,post⟩:=NLAFFTClientCauchyDenseTailExecution.tailProgram_correct
  K scheme hK hq n w r a b U V B output base s {p with pc:=0} rfl pp0 hs hApart
 let t:=relocateState (preparationProgram K).length f
 have et:=execute_sequence (preparationProgram K) (tailProgram K scheme) s p f tp tt ep hpEnd ef
 have ht : Halted (wholeProgram K scheme) t:=halted_sequence _ _ f hf
 have pt : Post n w r a b U V B output base s t:=
  ⟨post.count,post.width,post.outputBase,post.outputEnd,post.scratchStart,post.words,post.memory,post.indices,post.reals⟩
 refine ⟨tp+1+tt,t,et,ht,?_,pt⟩
 dsimp only [wholeClock]
 omega

theorem wholeProgram_product (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
 (n w r a b U V B output base : ℕ) (s : MachineState) (hp : s.pc=0)
 (h0 : s.indices 0=n) (h1 : s.indices 1=w) (h2 : s.indices 2=r)
 (ha : s.indices 15=a) (hb : s.indices 16=b) (hU : s.indices 17=U)
 (hV : s.indices 18=V) (hB : s.indices 19=B) (hout : s.indices 20=output) (hbase : s.indices 21=base)
 (hs : SourcesBefore n w r a b U V B output base)
 (hA : Set.InjOn (readComplex s.memory a) (↑(Finset.range n)))
 (hBnodes : Set.InjOn (readComplex s.memory b) (↑(Finset.range n)))
 (hApart : ∀ i j : Fin n,readComplex s.memory a i.val≠readComplex s.memory b j.val)
 (A : Matrix (Fin n) (Fin n) ℂ)
 (hDisp : Matrix.diagonal (fun i : Fin n=>readComplex s.memory a i.val)*A-
  A*Matrix.diagonal (fun j : Fin n=>readComplex s.memory b j.val)=rawMatrix s.memory U n w*rawMatrix s.memory V w n) :
 ∃ ticks t,execute (wholeProgram K scheme) ticks s=some t ∧ Halted (wholeProgram K scheme) t ∧
 ticks ≤ wholeClock K q R n w r base ∧ Post n w r a b U V B output base s t ∧
 (∀ i : Fin n,∀ j : Fin r,readComplex t.memory output (i.val*r+j.val)=(A*rawMatrix s.memory B n r) i j) := by
 obtain ⟨ticks,t,he,hh,hc,post⟩:=wholeProgram_correct K scheme hK hq n w r a b U V B output base
  s hp h0 h1 h2 ha hb hU hV hB hout hbase hs hA hBnodes hApart
 refine ⟨ticks,t,he,hh,hc,post,?_⟩
 intro i j
 have haFin:=NLACauchyNodeArrayAlgebra.finite_injective n (readComplex s.memory a) hA
 have hbFin:=NLACauchyNodeArrayAlgebra.finite_injective n (readComplex s.memory b) hBnodes
 exact (post.words i j).trans (NLACauchyPolynomialReduction.product_entry_from_modular_sum
  (fun i : Fin n=>readComplex s.memory a i.val) (fun j : Fin n=>readComplex s.memory b j.val)
  haFin hbFin hApart A (rawMatrix s.memory U n w) (rawMatrix s.memory V w n) (rawMatrix s.memory B n r) hDisp i j).symm

end NLAFFTClientCauchyDenseExecution
end
