module

/- Attributed source port of CauchyDenseCoreDownWork; original pinned source SHA256 86deaaeed5b530da35f1e2069b3612b9e76ff8fe0075f46126c8ecdf9ef2912a. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseTailDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientCauchyDenseCoreDown
open DeterministicSpectralRegularisation NLACauchyDenseLayout NLACauchyDenseSetup NLAFFTClientCauchyDenseArguments
open NLAFFTClientCauchyDenseProgram NLAFFTClientCauchyDensePreparationData NLACauchyDenseDomain NLAFFTClientCauchyDenseRemainderSemantic NLAFFTClientCauchyDenseTailData
open NLAFFTClientPolynomialCoefficientArrayView
variable {q R : ℕ}

theorem core_down_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
 (n w r a b U V B output base : ℕ) (original s : MachineState) (hp : s.pc=0)
 (h : Prepared n w r a b U V B output base original s) (hs : SourcesBefore n w r a b U V B output base) :
 let L:=remainderLayout n w r base
 let S:=NLAFFTClientBatchedGeneralQRemainderData.count L
 ∃ tc td c d,
 execute (NLAFFTClientCauchyDenseRemainderStage.coreProgram K scheme) tc s=some c ∧ Halted (NLAFFTClientCauchyDenseRemainderStage.coreProgram K scheme) c ∧
 execute NLAFFTClientCauchyDenseRemainderCopy.downProgram td {c with pc:=0}=some d ∧ Halted NLAFFTClientCauchyDenseRemainderCopy.downProgram d ∧
 tc+td ≤ 20+NLAFFTClientBatchedGeneralQRemainderExecution.remainderClock K q R L+12*r*S ∧
 Prepared n w r a b U V B output base original d ∧ d.indices 50031=S ∧
 (∀ row : Fin r,rowPolynomial d.memory (remainderCoefficients n w r base) S row.val=
  valuePolynomial n w r a b U V B original row) := by
 let L:=remainderLayout n w r base
 let S:=NLAFFTClientBatchedGeneralQRemainderData.count L
 obtain ⟨tc,c,ec,hc,cc,ctc,_c0,c2,c15,_c16,crows,cm,ci,cr⟩:=
  NLAFFTClientCauchyDenseRemainderStage.coreProgram_correct K scheme hK hq n w r a b U V B output base
   (modulus n b original) (modulus_monic n b original) (modulus_degree n b original) s hp h.cache hs h.Q_words
 have cc0 : Cached n w r a b U V B output base {c with pc:=0}:=
  cached_transfer n w r a b U V B output base c _ cc (fun _ _=>rfl)
 have hCount : S ≤ 2*n := by dsimp [S,L,remainderLayout,NLAFFTClientBatchedGeneralQRemainderData.count];omega
 have hAfter:=NLAFFTClientCauchyDenseRemainderCopy.output_after_arena n w r base
 obtain ⟨td,d,ed,hd,cd,ctd,dS,dcopy,dm,di,dr⟩:=NLAFFTClientCauchyDenseRemainderCopy.downProgram_correct
  n w r a b U V B output base S (NLAFFTClientBatchedGeneralQRemainderExecution.outputBase L)
  {c with pc:=0} rfl cc0 c2 c15 hCount hAfter
 have hCA : remainderCoefficients n w r base ≤ stageArena n w r base := by
  dsimp [stageArena,quotientValues,denominatorValues,remainderValues]
  omega
 have cprefix : ∀ x,x<remainderCoefficients n w r base → c.memory x=s.memory x := by
  intro x hx
  exact cm x (hx.trans_le hCA)
 have dprefix : ∀ x,x<remainderCoefficients n w r base → d.memory x=s.memory x := by
  intro x hx
  exact (dm x (Or.inl hx)).trans (cprefix x hx)
 have preparedD : Prepared n w r a b U V B output base original d:=
  h.transfer n w r a b U V B output base original s d cd dprefix
   (fun i hi=>(di i hi).trans (ci i hi)) (fun i hi=>(dr i hi).trans (cr i hi))
 have rows : ∀ row : Fin r,rowPolynomial d.memory (remainderCoefficients n w r base) S row.val=
  valuePolynomial n w r a b U V B original row := by
  intro row
  have copied:=copied_rows c.memory d.memory (NLAFFTClientBatchedGeneralQRemainderExecution.outputBase L)
   (remainderCoefficients n w r base) r S row.val row.isLt dcopy
  have cpolys:=crows row
  have canonical:=prepared_remainder n w r a b U V B output base original s h row
  exact copied.trans (cpolys.trans canonical)
 refine ⟨tc,td,c,d,ec,hc,ed,hd,?_,preparedD,dS,rows⟩
 simp only [L,S] at *
 omega

end NLAFFTClientCauchyDenseCoreDown
end
