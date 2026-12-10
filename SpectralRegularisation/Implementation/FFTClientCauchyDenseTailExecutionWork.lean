module

/- Attributed source port of CauchyDenseTailExecutionWork; original pinned source SHA256 75ea4a6b86f393fe7d20cdec3ec9f44486be30e6ddfe0a37921c69b87488ae38. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseEvaluatedWordsWork

@[expose] public section

noncomputable section
namespace NLAFFTClientCauchyDenseTailExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLACauchyDenseLayout NLACauchyDenseSetup NLAFFTClientCauchyDenseArguments NLAFFTClientCauchyDenseProgram NLACauchyDenseDomain
open NLAFFTClientCauchyDensePreparationData NLAFFTClientCauchyDenseTailData NLACauchyDenseStageExecution
open NLAFFTClientCauchyDensePreparedFrame NLAFFTClientCauchyDenseWordFrame NLAFFTClientCauchyDenseRemainderSemantic
open NLAPolynomialDegree
variable {q R : ℕ}

theorem tailProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
 (n w r a b U V B output base : ℕ) (original s : MachineState) (hp : s.pc=0)
 (h : Prepared n w r a b U V B output base original s) (hs : SourcesBefore n w r a b U V B output base)
 (hApart : ∀ i j : Fin n,readComplex original.memory a i.val≠readComplex original.memory b j.val) :
 ∃ ticks t,execute (tailProgram K scheme) ticks s=some t ∧ Halted (tailProgram K scheme) t ∧
 ticks ≤ tailClock K q R n w r base ∧ Post n w r a b U V B output base original t := by
 let L:=remainderLayout n w r base
 let S:=NLAFFTClientBatchedGeneralQRemainderData.count L
 obtain ⟨tc,td,c,d,ec,hc,ed,hd,ccd,pd,dS,dRows⟩:=NLAFFTClientCauchyDenseCoreDown.core_down_correct
  K scheme hK hq n w r a b U V B output base original s hp h hs
 have cd0 : Cached n w r a b U V B output base {d with pc:=0}:=
  cached_transfer n w r a b U V B output base d _ pd.cache (fun _ _=>rfl)
 have pd0 : Prepared n w r a b U V B output base original {d with pc:=0}:=
  pd.transfer n w r a b U V B output base original d _ cd0 (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
 have hCount : S ≤ 2*n := by dsimp [S,L,remainderLayout,NLAFFTClientBatchedGeneralQRemainderData.count];omega
 obtain ⟨te,tq,e,f,ee,he,ef,hf,cef,pf,evalF,denF,nzF⟩:=NLAFFTClientCauchyDenseEvaluatedWords.evaluate_correct
  K n w r a b U V B output base S hK original {d with pc:=0} rfl pd0 hs dS hCount dRows hApart
 have cf0 : Cached n w r a b U V B output base {f with pc:=0}:=
  cached_transfer n w r a b U V B output base f _ pf.cache (fun _ _=>rfl)
 obtain ⟨tu,u,eu,hu,cu,ctu,quoU,mu,iu,ru⟩:=NLAFFTClientCauchyDenseOutputStages.quotientProgram_correct
  n w r a b U V B output base {f with pc:=0} rfl cf0 hs nzF
 have hCQ : remainderCoefficients n w r base ≤ quotientValues n w r base := by
  dsimp [quotientValues,denominatorValues,remainderValues]
  omega
 have lowU : ∀ x,x<remainderCoefficients n w r base → u.memory x=f.memory x := by
  intro x hx
  exact mu x (Or.inl (hx.trans_le hCQ))
 have pu : Prepared n w r a b U V B output base original u:=
  pf.transfer n w r a b U V B output base original f u cu lowU iu ru
 have valuesU : ∀ i : Fin n,∀ j : Fin r,readComplex u.memory (quotientValues n w r base) (j.val*n+i.val)=
  value n w r a b U V B original i j := by
  intro i j
  have hword:=quoU j.val j.isLt i.val i.isLt
  rw [evalF i j,denF i] at hword
  exact hword
 have cu0 : Cached n w r a b U V B output base {u with pc:=0}:=
  cached_transfer n w r a b U V B output base u _ cu (fun _ _=>rfl)
 obtain ⟨tv,v,ev,hv,cv,ctv,wordsV,mv,iv,rv⟩:=NLAFFTClientCauchyDenseOutputStages.outputProgram_correct
  n w r a b U V B output base {u with pc:=0} rfl cu0 hs
 have cv0 : Cached n w r a b U V B output base {v with pc:=0}:=
  cached_transfer n w r a b U V B output base v _ cv (fun _ _=>rfl)
 obtain ⟨z,ez,hz,cz,z0,z1,z15,z16,z17,zm,zr,zi⟩:=NLAFFTClientCauchyDenseReturnStage.returnProgram_correct
  n w r a b U V B output base {v with pc:=0} rfl cv0
 have postZ : Post n w r a b U V B output base original z := by
  refine ⟨z0,z1,z15,z16,z17,?_,?_,?_,?_⟩
  · intro i j
    have hword:=wordsV i.val i.isLt j.val j.isLt
    have hvalue:=valuesU i j
    have heq : n*j.val+i.val=j.val*n+i.val := by rw [Nat.mul_comm n j.val]
    rw [heq,hvalue] at hword
    simpa only [zm,Nat.mul_comm] using hword
  · intro x hx hx2
    have hx3 : x<output ∨ output+2*r*n ≤ x := by
     simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hx2
    exact (congrFun zm x).trans ((mv x hx3).trans (pu.memory x hx))
  · intro i hi
    exact (zi i (by omega)).trans ((iv i hi).trans (pu.indices i hi))
  · intro i hi
    exact (congrFun zr i).trans ((rv i hi).trans (pu.reals i hi))
 let outTail:=relocateState NLAFFTClientCauchyDenseOutputStages.outputProgram.length z
 have eOutTail:=execute_sequence NLAFFTClientCauchyDenseOutputStages.outputProgram (program NLAFFTClientCauchyDenseProgram.returnAssignments)
  {u with pc:=0} v z tv 7 ev hv ez
 have hOutTail : Halted (sequenceProgram NLAFFTClientCauchyDenseOutputStages.outputProgram (program NLAFFTClientCauchyDenseProgram.returnAssignments)) outTail:=
  halted_sequence _ _ z hz
 let quoTail:=relocateState NLAFFTClientCauchyDenseOutputStages.quotientProgram.length outTail
 have eQuoTail:=execute_sequence NLAFFTClientCauchyDenseOutputStages.quotientProgram
  (sequenceProgram NLAFFTClientCauchyDenseOutputStages.outputProgram (program NLAFFTClientCauchyDenseProgram.returnAssignments))
  {f with pc:=0} u outTail tu (tv+1+7) eu hu eOutTail
 have hQuoTail : Halted (sequenceProgram NLAFFTClientCauchyDenseOutputStages.quotientProgram
  (sequenceProgram NLAFFTClientCauchyDenseOutputStages.outputProgram (program NLAFFTClientCauchyDenseProgram.returnAssignments))) quoTail:=
  halted_sequence _ _ outTail hOutTail
 let denTail:=relocateState (NLAFFTClientCauchyDenseValueStages.denominatorProgram K).length quoTail
 have eDenTail:=execute_sequence (NLAFFTClientCauchyDenseValueStages.denominatorProgram K)
  (sequenceProgram NLAFFTClientCauchyDenseOutputStages.quotientProgram
   (sequenceProgram NLAFFTClientCauchyDenseOutputStages.outputProgram (program NLAFFTClientCauchyDenseProgram.returnAssignments)))
  {e with pc:=0} f quoTail tq (tu+1+(tv+1+7)) ef hf eQuoTail
 have hDenTail : Halted (sequenceProgram (NLAFFTClientCauchyDenseValueStages.denominatorProgram K)
  (sequenceProgram NLAFFTClientCauchyDenseOutputStages.quotientProgram
   (sequenceProgram NLAFFTClientCauchyDenseOutputStages.outputProgram (program NLAFFTClientCauchyDenseProgram.returnAssignments)))) denTail:=
  halted_sequence _ _ quoTail hQuoTail
 let evalTail:=relocateState (NLAFFTClientCauchyDenseValueStages.evaluationProgram K).length denTail
 have eEvalTail:=execute_sequence (NLAFFTClientCauchyDenseValueStages.evaluationProgram K)
  (sequenceProgram (NLAFFTClientCauchyDenseValueStages.denominatorProgram K)
   (sequenceProgram NLAFFTClientCauchyDenseOutputStages.quotientProgram
    (sequenceProgram NLAFFTClientCauchyDenseOutputStages.outputProgram (program NLAFFTClientCauchyDenseProgram.returnAssignments))))
  {d with pc:=0} e denTail te (tq+1+(tu+1+(tv+1+7))) ee he eDenTail
 have hEvalTail : Halted (sequenceProgram (NLAFFTClientCauchyDenseValueStages.evaluationProgram K)
  (sequenceProgram (NLAFFTClientCauchyDenseValueStages.denominatorProgram K)
   (sequenceProgram NLAFFTClientCauchyDenseOutputStages.quotientProgram
    (sequenceProgram NLAFFTClientCauchyDenseOutputStages.outputProgram (program NLAFFTClientCauchyDenseProgram.returnAssignments))))) evalTail:=
  halted_sequence _ _ denTail hDenTail
 let downTail:=relocateState NLAFFTClientCauchyDenseRemainderCopy.downProgram.length evalTail
 have eDownTail:=execute_sequence NLAFFTClientCauchyDenseRemainderCopy.downProgram
  (sequenceProgram (NLAFFTClientCauchyDenseValueStages.evaluationProgram K)
   (sequenceProgram (NLAFFTClientCauchyDenseValueStages.denominatorProgram K)
    (sequenceProgram NLAFFTClientCauchyDenseOutputStages.quotientProgram
     (sequenceProgram NLAFFTClientCauchyDenseOutputStages.outputProgram (program NLAFFTClientCauchyDenseProgram.returnAssignments)))))
  {c with pc:=0} d evalTail td (te+1+(tq+1+(tu+1+(tv+1+7)))) ed hd eEvalTail
 have hDownTail : Halted (sequenceProgram NLAFFTClientCauchyDenseRemainderCopy.downProgram
  (sequenceProgram (NLAFFTClientCauchyDenseValueStages.evaluationProgram K)
   (sequenceProgram (NLAFFTClientCauchyDenseValueStages.denominatorProgram K)
    (sequenceProgram NLAFFTClientCauchyDenseOutputStages.quotientProgram
     (sequenceProgram NLAFFTClientCauchyDenseOutputStages.outputProgram (program NLAFFTClientCauchyDenseProgram.returnAssignments)))))) downTail:=
  halted_sequence _ _ evalTail hEvalTail
 let t:=relocateState (NLAFFTClientCauchyDenseRemainderStage.coreProgram K scheme).length downTail
 have et:=execute_sequence (NLAFFTClientCauchyDenseRemainderStage.coreProgram K scheme)
  (sequenceProgram NLAFFTClientCauchyDenseRemainderCopy.downProgram
   (sequenceProgram (NLAFFTClientCauchyDenseValueStages.evaluationProgram K)
    (sequenceProgram (NLAFFTClientCauchyDenseValueStages.denominatorProgram K)
     (sequenceProgram NLAFFTClientCauchyDenseOutputStages.quotientProgram
      (sequenceProgram NLAFFTClientCauchyDenseOutputStages.outputProgram (program NLAFFTClientCauchyDenseProgram.returnAssignments))))))
  s c downTail tc (td+1+(te+1+(tq+1+(tu+1+(tv+1+7))))) ec hc eDownTail
 have ht : Halted (tailProgram K scheme) t:=halted_sequence _ _ downTail hDownTail
 have postT : Post n w r a b U V B output base original t:=
  ⟨postZ.count,postZ.width,postZ.outputBase,postZ.outputEnd,postZ.scratchStart,postZ.words,postZ.memory,postZ.indices,postZ.reals⟩
 refine ⟨tc+1+(td+1+(te+1+(tq+1+(tu+1+(tv+1+7))))),t,et,ht,?_,postT⟩
 simp only [tailClock,L,S] at *
 omega

end NLAFFTClientCauchyDenseTailExecution
end
