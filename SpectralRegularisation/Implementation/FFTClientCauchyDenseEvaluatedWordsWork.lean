module

/- Attributed source port of CauchyDenseEvaluatedWordsWork; original pinned source SHA256 9b2f2acbde35ead69f9765da888fa8457f85cab48e50e1f94893ffc2513890a2. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseCoreDownWork

@[expose] public section

noncomputable section
namespace NLAFFTClientCauchyDenseEvaluatedWords
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientPolynomialCoefficientArrayView
open NLACauchyDenseLayout NLACauchyDenseSetup NLAFFTClientCauchyDenseArguments NLACauchyDenseDomain
open NLAFFTClientCauchyDensePreparedFrame NLAFFTClientCauchyDenseWordFrame NLAFFTClientCauchyDensePreparationData NLAFFTClientCauchyDenseRemainderSemantic NLAFFTClientCauchyDenseTailData

theorem evaluate_correct (K n w r a b U V B output base S : ℕ) (hK : 32 ≤ K)
 (original s : MachineState) (hp : s.pc=0)
 (h : Prepared n w r a b U V B output base original s) (hs : SourcesBefore n w r a b U V B output base)
 (hS : s.indices 50031=S) (hCount : S ≤ 2*n)
 (hRows : ∀ j : Fin r,rowPolynomial s.memory (remainderCoefficients n w r base) S j.val=valuePolynomial n w r a b U V B original j)
 (hApart : ∀ i j : Fin n,readComplex original.memory a i.val≠readComplex original.memory b j.val) :
 ∃ te tq e d,
 execute (NLAFFTClientCauchyDenseValueStages.evaluationProgram K) te s=some e ∧ Halted (NLAFFTClientCauchyDenseValueStages.evaluationProgram K) e ∧
 execute (NLAFFTClientCauchyDenseValueStages.denominatorProgram K) tq {e with pc:=0}=some d ∧ Halted (NLAFFTClientCauchyDenseValueStages.denominatorProgram K) d ∧
 te+tq ≤ 15+NLAFFTClientBatchedNodeEvaluationBatchLoop.batchClock K r S n+NLAFFTClientBatchedNodeEvaluationExecution.rowClock K (n+1) n ∧
 Prepared n w r a b U V B output base original d ∧
 (∀ i : Fin n,∀ j : Fin r,readComplex d.memory (remainderValues n w r base) (j.val*n+i.val)=
  (valuePolynomial n w r a b U V B original j).eval (readComplex original.memory a i.val)) ∧
 (∀ i : Fin n,readComplex d.memory (denominatorValues n w r base) i.val=
  (modulus n b original).eval (readComplex original.memory a i.val)) ∧
 (∀ i,i<n → readComplex d.memory (denominatorValues n w r base) i≠0) := by
 obtain ⟨te,e,ee,he,ce,cte,ewords,em,ei,er⟩:=NLAFFTClientCauchyDenseValueStages.evaluationProgram_correct
  K n w r a b U V B output base S hK s hp h.cache hs hS hCount
 have hCV : remainderCoefficients n w r base ≤ remainderValues n w r base := by dsimp [remainderValues];omega
 have hCA : remainderCoefficients n w r base ≤ stageArena n w r base := by
  dsimp [stageArena,quotientValues,denominatorValues,remainderValues]
  omega
 have emPrefix : ∀ x,x<remainderCoefficients n w r base → e.memory x=s.memory x := by
  intro x hx
  exact em x (Or.inl (hx.trans_le hCV)) (Or.inl (hx.trans_le hCA))
 have pe : Prepared n w r a b U V B output base original e:=
  h.transfer n w r a b U V B output base original s e ce emPrefix ei er
 have aOriginal := finite_nodes original.memory s.memory base a n h.memory hs.a_end
 have valuesE : ∀ i : Fin n,∀ j : Fin r,readComplex e.memory (remainderValues n w r base) (j.val*n+i.val)=
  (valuePolynomial n w r a b U V B original j).eval (readComplex original.memory a i.val) := by
  intro i j
  have hword:=ewords j.val j.isLt i.val i.isLt
  rw [hRows j] at hword
  have hn:=congrFun aOriginal i
  rw [hn] at hword
  exact hword
 have ce0 : Cached n w r a b U V B output base {e with pc:=0}:=
  cached_transfer n w r a b U V B output base e _ ce (fun _ _=>rfl)
 obtain ⟨tq,d,eq,hd,cd,ctq,qwords,dm,di,dr⟩:=NLAFFTClientCauchyDenseValueStages.denominatorProgram_correct
  K n w r a b U V B output base hK {e with pc:=0} rfl ce0 hs
 have hCD : remainderCoefficients n w r base ≤ denominatorValues n w r base := by
  dsimp [denominatorValues,remainderValues]
  omega
 have dmPrefix : ∀ x,x<remainderCoefficients n w r base → d.memory x=e.memory x := by
  intro x hx
  exact dm x (Or.inl (hx.trans_le hCD)) (Or.inl (hx.trans_le hCA))
 have pd : Prepared n w r a b U V B output base original d:=
  pe.transfer n w r a b U V B output base original e d cd dmPrefix di dr
 have denominatorArena : denominatorValues n w r base ≤ stageArena n w r base := by
  dsimp [stageArena,quotientValues]
  omega
 have dLow:=prefix_of_output_frame e.memory d.memory (denominatorValues n w r base) (2*n) (stageArena n w r base)
  (NLAFFTClientBatchedNodeEvaluationExecution.scratchEnd K (n+1) n (stageArena n w r base)) dm denominatorArena
 have valuesD : ∀ i : Fin n,∀ j : Fin r,readComplex d.memory (remainderValues n w r base) (j.val*n+i.val)=
  (valuePolynomial n w r a b U V B original j).eval (readComplex original.memory a i.val) := by
  intro i j
  have hEnd : remainderValues n w r base+2*(r*n) ≤ denominatorValues n w r base := by
   simp only [denominatorValues,Nat.mul_assoc]
   omega
  have hm:=Nat.mul_le_mul_right n (Nat.succ_le_iff.mpr j.isLt)
  have hi:=i.isLt
  have kept:=before_word e.memory d.memory (denominatorValues n w r base) (remainderValues n w r base) (j.val*n+i.val) dLow (by nlinarith)
  exact kept.trans (valuesE i j)
 have aOriginalE:=finite_nodes original.memory e.memory base a n pe.memory hs.a_end
 have Qpoly:=stored_modulus n w r a b U V B output base original e pe.Q_words
 have denD : ∀ i : Fin n,readComplex d.memory (denominatorValues n w r base) i.val=
  (modulus n b original).eval (readComplex original.memory a i.val) := by
  intro i
  have hword:=qwords i.val i.isLt
  rw [Qpoly,congrFun aOriginalE i] at hword
  exact hword
 have nzD : ∀ i,i<n → readComplex d.memory (denominatorValues n w r base) i≠0 := by
  intro i hi
  rw [denD ⟨i,hi⟩]
  exact NLACauchyPolynomialReduction.nodePolynomial_eval_ne_zero
   (fun i : Fin n=>readComplex original.memory a i.val) (fun j : Fin n=>readComplex original.memory b j.val) hApart ⟨i,hi⟩
 refine ⟨te,tq,e,d,ee,he,eq,hd,?_,pd,valuesD,denD,nzD⟩
 omega

end NLAFFTClientCauchyDenseEvaluatedWords
end
