module

/- Attributed source port of CauchyDenseCallerWork; original pinned source SHA256 25c9ee6a13e0406c690fc6cddd09209b19f6bf50084ade9751b0f472bb0215c0. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseExecutionWork

@[expose] public section

noncomputable section
namespace NLAFFTClientCauchyDenseCaller
open DeterministicSpectralRegularisation NLAFFTClientCauchyDenseExecution NLAFFTClientCauchyDenseTailData NLACauchyDenseDomain
open NLAFFTClientCauchyDenseCanonicalData NLAPolynomialDegree
variable {q R : ℕ}

theorem wholeProgram_in_caller (before after : Program) (stop : Instruction) (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
 (n w r a b U V B output base : ℕ) (s : MachineState) (hp : s.pc=before.length)
 (h0 : s.indices 0=n) (h1 : s.indices 1=w) (h2 : s.indices 2=r)
 (ha : s.indices 15=a) (hb : s.indices 16=b) (hU : s.indices 17=U)
 (hV : s.indices 18=V) (hB : s.indices 19=B) (hout : s.indices 20=output) (hbase : s.indices 21=base)
 (hs : SourcesBefore n w r a b U V B output base)
 (hA : Set.InjOn (readComplex s.memory a) (↑(Finset.range n)))
 (hBnodes : Set.InjOn (readComplex s.memory b) (↑(Finset.range n)))
 (hApart : ∀ i j : Fin n,readComplex s.memory a i.val≠readComplex s.memory b j.val) :
 ∃ ticks t,execute (embedProgram before (wholeProgram K scheme) after stop) ticks s=some t ∧
 (embedProgram before (wholeProgram K scheme) after stop)[t.pc]?=some stop ∧
 ticks ≤ wholeClock K q R n w r base ∧ Post n w r a b U V B output base s t := by
 obtain ⟨ticks,t,he,hh,hc,post⟩:=wholeProgram_correct K scheme hK hq n w r a b U V B output base
  {s with pc:=0} rfl h0 h1 h2 ha hb hU hV hB hout hbase hs hA hBnodes hApart
 have hState : relocateState before.length {s with pc:=0}=s := by
  cases s <;> simp_all [relocateState]
 have hemb:=embedProgram_execute before (wholeProgram K scheme) after stop ticks {s with pc:=0} t he
 rw [hState] at hemb
 have hstop:=embedProgram_halt_target before (wholeProgram K scheme) after stop t hh
 let final:=relocateState before.length t
 have postFinal : Post n w r a b U V B output base s final:=
  ⟨post.count,post.width,post.outputBase,post.outputEnd,post.scratchStart,post.words,post.memory,post.indices,post.reals⟩
 exact ⟨ticks,final,hemb,hstop,hc,postFinal⟩

theorem wholeProgram_product_in_caller (before after : Program) (stop : Instruction) (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
 (n w r a b U V B output base : ℕ) (s : MachineState) (hp : s.pc=before.length)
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
 ∃ ticks t,execute (embedProgram before (wholeProgram K scheme) after stop) ticks s=some t ∧
 (embedProgram before (wholeProgram K scheme) after stop)[t.pc]?=some stop ∧
 ticks ≤ wholeClock K q R n w r base ∧ Post n w r a b U V B output base s t ∧
 (∀ i : Fin n,∀ j : Fin r,readComplex t.memory output (i.val*r+j.val)=(A*rawMatrix s.memory B n r) i j) := by
 obtain ⟨ticks,t,he,hstop,hc,post⟩:=wholeProgram_in_caller before after stop K scheme hK hq n w r a b U V B output base
  s hp h0 h1 h2 ha hb hU hV hB hout hbase hs hA hBnodes hApart
 refine ⟨ticks,t,he,hstop,hc,post,?_⟩
 intro i j
 have haFin:=NLACauchyNodeArrayAlgebra.finite_injective n (readComplex s.memory a) hA
 have hbFin:=NLACauchyNodeArrayAlgebra.finite_injective n (readComplex s.memory b) hBnodes
 exact (post.words i j).trans (NLACauchyPolynomialReduction.product_entry_from_modular_sum
  (fun i : Fin n=>readComplex s.memory a i.val) (fun j : Fin n=>readComplex s.memory b j.val)
  haFin hbFin hApart A (rawMatrix s.memory U n w) (rawMatrix s.memory V w n) (rawMatrix s.memory B n r) hDisp i j).symm

end NLAFFTClientCauchyDenseCaller
end
