module

/- Attributed source port of CauchyDensePreparationExecutionWork; original pinned source SHA256 37e6ce9b22003fe868a8f643679c6abb97e1a2480c2d238ef637991af33c59d8. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyDensePreparationDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientCauchyDensePreparationExecution
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
open NLACauchyDenseLayout NLACauchyDenseSetup NLAFFTClientCauchyDenseArguments NLACauchyDenseDomain
open NLACauchyDenseStageExecution NLAFFTClientCauchyDenseWordFrame NLAFFTClientCauchyDensePreparedFrame
open NLAFFTClientCauchyDenseCanonicalData NLAFFTClientCauchyDensePreparationData NLAPolynomialDegree
open NLAFFTClientPolynomialCoefficientArrayView

theorem preparationProgram_correct (K n w r a b U V B output base : ℕ) (hK : 32 ≤ K)
 (s : MachineState) (hp : s.pc=0) (h0 : s.indices 0=n) (h1 : s.indices 1=w) (h2 : s.indices 2=r)
 (ha : s.indices 15=a) (hb : s.indices 16=b) (hU : s.indices 17=U)
 (hV : s.indices 18=V) (hB : s.indices 19=B) (hout : s.indices 20=output)
 (hbase : s.indices 21=base) (hs : SourcesBefore n w r a b U V B output base)
 (hA : Set.InjOn (readComplex s.memory a) (↑(Finset.range n)))
 (hBnodes : Set.InjOn (readComplex s.memory b) (↑(Finset.range n))) :
 ∃ ticks t,execute (preparationProgram K) ticks s=some t ∧ Halted (preparationProgram K) t ∧
 ticks ≤ preparationClock K n w r ∧ Prepared n w r a b U V B output base s t := by
 have order:=ordered n w r base
 have before : base ≤ uTranspose n w r base ∧ base ≤ leftPolynomial n w r base ∧
  base ≤ rightPolynomial n w r base ∧ base ≤ rhsPolynomial n w r base ∧ base ≤ nodePolynomial n w r base := by
  dsimp [nodePolynomial,rhsPolynomial,rightPolynomial,leftPolynomial,bTranspose,uTranspose]
  omega
 obtain ⟨tp,s0,ep,hp0,c0,cp,u0,b0,m0,i0,r0⟩:=NLAFFTClientCauchyDenseTransposePrefix.prefixProgram_correct
  n w r a b U V B output base s hp h0 h1 h2 ha hb hU hV hB hout hbase hs
 have raw0 : ∀ x,x<base → s0.memory x=s.memory x := by
  intro x hx
  exact m0 x (Or.inl (hx.trans_le before.1))
 have a0:=nodes_injective s.memory s0.memory base a n raw0 hs.a_end hA
 have c0reset : Cached n w r a b U V B output base {s0 with pc:=0}:=
  cached_transfer n w r a b U V B output base s0 _ c0 (fun _ _=>rfl)
 obtain ⟨tl,s1,el,hl,c1,cl,L1,m1,i1,r1⟩:=NLAFFTClientCauchyDensePolynomialStages.leftProgram_correct
  K n w r a b U V B output base hK {s0 with pc:=0} rfl c0reset hs a0
 have leftArena : leftPolynomial n w r base ≤ stageArena n w r base := by
  have h:=(left_domain n w r a b U V B output base hs).2.2
  omega
 have p1:=prefix_of_output_frame s0.memory s1.memory (leftPolynomial n w r base) (w*(2*n))
  (stageArena n w r base) (NLAFFTClientPolynomialInterpolationLayout.endAddress K n (stageArena n w r base)) m1 leftArena
 have raw1:=prefix_transitive s.memory s0.memory s1.memory base raw0
  (prefix_restrict s0.memory s1.memory base (leftPolynomial n w r base) p1 before.2.1)
 have b1:=nodes_injective s.memory s1.memory base b n raw1 hs.b_end hBnodes
 have c1reset : Cached n w r a b U V B output base {s1 with pc:=0}:=
  cached_transfer n w r a b U V B output base s1 _ c1 (fun _ _=>rfl)
 obtain ⟨tr,s2,er,hr,c2,cr,R2,m2,i2,r2⟩:=NLAFFTClientCauchyDensePolynomialStages.rightProgram_correct
  K n w r a b U V B output base hK {s1 with pc:=0} rfl c1reset hs
 have rightArena : rightPolynomial n w r base ≤ stageArena n w r base := by
  have h:=(right_domain n w r a b U V B output base hs).2.2
  omega
 have p2:=prefix_of_output_frame s1.memory s2.memory (rightPolynomial n w r base) (w*(2*n))
  (stageArena n w r base) (NLAFFTClientBatchedNodeWeightedExecution.scratchEnd K n (stageArena n w r base)) m2 rightArena
 have raw2:=prefix_transitive s.memory s1.memory s2.memory base raw1
  (prefix_restrict s1.memory s2.memory base (rightPolynomial n w r base) p2 before.2.2.1)
 have b2:=nodes_injective s.memory s2.memory base b n raw2 hs.b_end hBnodes
 have c2reset : Cached n w r a b U V B output base {s2 with pc:=0}:=
  cached_transfer n w r a b U V B output base s2 _ c2 (fun _ _=>rfl)
 obtain ⟨tw,s3,ew,hw,c3,cw,W3,m3,i3,r3⟩:=NLAFFTClientCauchyDensePolynomialStages.rhsProgram_correct
  K n w r a b U V B output base hK {s2 with pc:=0} rfl c2reset hs b2
 have rhsArena : rhsPolynomial n w r base ≤ stageArena n w r base := by
  have h:=(rhs_domain n w r a b U V B output base hs).2.2
  omega
 have p3:=prefix_of_output_frame s2.memory s3.memory (rhsPolynomial n w r base) (r*(2*n))
  (stageArena n w r base) (NLAFFTClientPolynomialInterpolationLayout.endAddress K n (stageArena n w r base)) m3 rhsArena
 have raw3:=prefix_transitive s.memory s2.memory s3.memory base raw2
  (prefix_restrict s2.memory s3.memory base (rhsPolynomial n w r base) p3 before.2.2.2.1)
 have c3reset : Cached n w r a b U V B output base {s3 with pc:=0}:=
  cached_transfer n w r a b U V B output base s3 _ c3 (fun _ _=>rfl)
 obtain ⟨tq,s4,eq,hq,c4,cq,Q4,_qMonic,_qDegree,m4,i4,r4⟩:=NLAFFTClientCauchyDenseNodeProductStage.QProgram_correct
  K n w r a b U V B output base hK {s3 with pc:=0} rfl c3reset hs
 have QArena : nodePolynomial n w r base ≤ stageArena n w r base := by
  have h:=(Q_domain n w r a b U V B output base hs).2
  omega
 have p4:=prefix_of_output_frame s3.memory s4.memory (nodePolynomial n w r base) (2*(n+1))
  (stageArena n w r base) (NLAFFTClientCauchyNodeProductExecution.scratchEnd K n (stageArena n w r base)) m4 QArena
 have raw4:=prefix_transitive s.memory s3.memory s4.memory base raw3
  (prefix_restrict s3.memory s4.memory base (nodePolynomial n w r base) p4 before.2.2.2.2)
 have hLR : leftPolynomial n w r base ≤ rightPolynomial n w r base := by dsimp [rightPolynomial];omega
 have hRW : rightPolynomial n w r base ≤ rhsPolynomial n w r base := by dsimp [rhsPolynomial];omega
 have hWQ : rhsPolynomial n w r base ≤ nodePolynomial n w r base := by dsimp [nodePolynomial];omega
 have p02:=prefix_transitive s0.memory s1.memory s2.memory (leftPolynomial n w r base) p1
  (prefix_restrict s1.memory s2.memory (leftPolynomial n w r base) (rightPolynomial n w r base) p2 hLR)
 have p13:=prefix_transitive s1.memory s2.memory s3.memory (rightPolynomial n w r base) p2
  (prefix_restrict s2.memory s3.memory (rightPolynomial n w r base) (rhsPolynomial n w r base) p3 hRW)
 have p14:=prefix_transitive s1.memory s3.memory s4.memory (rightPolynomial n w r base) p13
  (prefix_restrict s3.memory s4.memory (rightPolynomial n w r base) (nodePolynomial n w r base) p4 (hRW.trans hWQ))
 have p24:=prefix_transitive s2.memory s3.memory s4.memory (rhsPolynomial n w r base) p3
  (prefix_restrict s3.memory s4.memory (rhsPolynomial n w r base) (nodePolynomial n w r base) p4 hWQ)
 have aFinite0:=finite_nodes s.memory s0.memory base a n raw0 hs.a_end
 have bFinite1:=finite_nodes s.memory s1.memory base b n raw1 hs.b_end
 have bFinite2:=finite_nodes s.memory s2.memory base b n raw2 hs.b_end
 have bFinite3:=finite_nodes s.memory s3.memory base b n raw3 hs.b_end
 have uMatrix0:=transpose_left s.memory s0.memory U (uTranspose n w r base) n w
  (fun l i=>u0 l.val l.isLt i.val i.isLt)
 have bMatrix0:=transpose_rhs s.memory s0.memory B (bTranspose n w r base) n r
  (fun j i=>b0 j.val j.isLt i.val i.isLt)
 have bEnd : bTranspose n w r base+2*(n*r) ≤ leftPolynomial n w r base := by
  simp only [leftPolynomial,Nat.mul_assoc]
  omega
 have bMatrix2 : rhsMatrix s2.memory (bTranspose n w r base) n r=rawMatrix s.memory B n r :=
  (rhs_matrix s0.memory s2.memory (leftPolynomial n w r base) (bTranspose n w r base) n r p02 bEnd).trans bMatrix0
 have vEnd : V+2*(w*n) ≤ base := by simpa only [Nat.mul_assoc] using hs.V_end
 have vMatrix1 : rightMatrix s1.memory V w n=rawMatrix s.memory V w n :=
  raw_matrix s.memory s1.memory base V w n raw1 vEnd
 have left1 : ∀ l : Fin w,rowPolynomial s1.memory (leftPolynomial n w r base) n l.val=
  NLACauchyPolynomialReduction.leftPolynomial (fun i : Fin n=>readComplex s.memory a i.val) (rawMatrix s.memory U n w) l := by
  intro l
  have h:=(L1 l.val l.isLt).trans (left_row n w (uTranspose n w r base) (readComplex s0.memory a) s0.memory a0 l)
  rw [aFinite0,uMatrix0] at h
  exact h
 have right2 : ∀ l : Fin w,rowPolynomial s2.memory (rightPolynomial n w r base) n l.val=
  NLACauchyPolynomialReduction.rightPolynomial (fun i : Fin n=>readComplex s.memory b i.val) (rawMatrix s.memory V w n) l := by
  intro l
  have h:=(R2 l.val l.isLt).trans (right_row n w V (readComplex s1.memory b) s1.memory b1 l)
  rw [bFinite1,vMatrix1] at h
  exact h
 have rhs3 : ∀ j : Fin r,rowPolynomial s3.memory (rhsPolynomial n w r base) n j.val=
  NLACauchyPolynomialReduction.rhsPolynomial (fun i : Fin n=>readComplex s.memory b i.val) (rawMatrix s.memory B n r) j := by
  intro j
  have h:=(W3 j.val j.isLt).trans (rhs_row n r (bTranspose n w r base) (readComplex s2.memory b) s2.memory b2 j)
  rw [bFinite2,bMatrix2] at h
  exact h
 have leftEnd : leftPolynomial n w r base+2*(w*n) ≤ rightPolynomial n w r base := by
  simp only [rightPolynomial,Nat.mul_assoc]
  omega
 have rightEnd : rightPolynomial n w r base+2*(w*n) ≤ rhsPolynomial n w r base := by
  simp only [rhsPolynomial,Nat.mul_assoc]
  omega
 have rhsEnd : rhsPolynomial n w r base+2*(r*n) ≤ nodePolynomial n w r base := by
  simp only [nodePolynomial,Nat.mul_assoc]
  omega
 have left4 : ∀ l : Fin w,rowPolynomial s4.memory (leftPolynomial n w r base) n l.val=
  NLACauchyPolynomialReduction.leftPolynomial (fun i : Fin n=>readComplex s.memory a i.val) (rawMatrix s.memory U n w) l := by
  intro l
  exact (row_polynomial s1.memory s4.memory (rightPolynomial n w r base) (leftPolynomial n w r base) w n l.val p14 leftEnd l.isLt).trans (left1 l)
 have right4 : ∀ l : Fin w,rowPolynomial s4.memory (rightPolynomial n w r base) n l.val=
  NLACauchyPolynomialReduction.rightPolynomial (fun i : Fin n=>readComplex s.memory b i.val) (rawMatrix s.memory V w n) l := by
  intro l
  exact (row_polynomial s2.memory s4.memory (rhsPolynomial n w r base) (rightPolynomial n w r base) w n l.val p24 rightEnd l.isLt).trans (right2 l)
 have rhs4 : ∀ j : Fin r,rowPolynomial s4.memory (rhsPolynomial n w r base) n j.val=
  NLACauchyPolynomialReduction.rhsPolynomial (fun i : Fin n=>readComplex s.memory b i.val) (rawMatrix s.memory B n r) j := by
  intro j
  exact (row_polynomial s3.memory s4.memory (nodePolynomial n w r base) (rhsPolynomial n w r base) r n j.val p4 rhsEnd j.isLt).trans (rhs3 j)
 have pointEq : NLAPolynomialProductTreeProduct.pointProduct n (readComplex s3.memory b)=
  NLACauchyPolynomialReduction.nodePolynomial (fun j : Fin n=>readComplex s.memory b j.val) := by
  rw [←node_polynomial_eq_tree,bFinite3]
 have q4 : ∀ i,i<n+1 → readComplex s4.memory (nodePolynomial n w r base) i=
  (NLACauchyPolynomialReduction.nodePolynomial (fun j : Fin n=>readComplex s.memory b j.val)).coeff i := by
  intro i hi
  exact (Q4 i hi).trans (congrArg (fun p : Polynomial ℂ=>p.coeff i) pointEq)
 let qTail:=relocateState (NLAFFTClientCauchyDensePolynomialStages.rhsProgram K).length s4
 have eqTail:=execute_sequence (NLAFFTClientCauchyDensePolynomialStages.rhsProgram K) (NLAFFTClientCauchyDenseNodeProductStage.QProgram K)
  {s2 with pc:=0} s3 s4 tw tq ew hw eq
 have hqTail : Halted (sequenceProgram (NLAFFTClientCauchyDensePolynomialStages.rhsProgram K) (NLAFFTClientCauchyDenseNodeProductStage.QProgram K)) qTail :=
  halted_sequence _ _ s4 hq
 let rTail:=relocateState (NLAFFTClientCauchyDensePolynomialStages.rightProgram K).length qTail
 have erTail:=execute_sequence (NLAFFTClientCauchyDensePolynomialStages.rightProgram K)
  (sequenceProgram (NLAFFTClientCauchyDensePolynomialStages.rhsProgram K) (NLAFFTClientCauchyDenseNodeProductStage.QProgram K))
  {s1 with pc:=0} s2 qTail tr (tw+1+tq) er hr eqTail
 have hrTail : Halted (sequenceProgram (NLAFFTClientCauchyDensePolynomialStages.rightProgram K)
  (sequenceProgram (NLAFFTClientCauchyDensePolynomialStages.rhsProgram K) (NLAFFTClientCauchyDenseNodeProductStage.QProgram K))) rTail :=
  halted_sequence _ _ qTail hqTail
 let lTail:=relocateState (NLAFFTClientCauchyDensePolynomialStages.leftProgram K).length rTail
 have elTail:=execute_sequence (NLAFFTClientCauchyDensePolynomialStages.leftProgram K)
  (sequenceProgram (NLAFFTClientCauchyDensePolynomialStages.rightProgram K)
   (sequenceProgram (NLAFFTClientCauchyDensePolynomialStages.rhsProgram K) (NLAFFTClientCauchyDenseNodeProductStage.QProgram K)))
  {s0 with pc:=0} s1 rTail tl (tr+1+(tw+1+tq)) el hl erTail
 have hlTail : Halted (sequenceProgram (NLAFFTClientCauchyDensePolynomialStages.leftProgram K)
  (sequenceProgram (NLAFFTClientCauchyDensePolynomialStages.rightProgram K)
   (sequenceProgram (NLAFFTClientCauchyDensePolynomialStages.rhsProgram K) (NLAFFTClientCauchyDenseNodeProductStage.QProgram K)))) lTail :=
  halted_sequence _ _ rTail hrTail
 let t:=relocateState NLAFFTClientCauchyDenseTransposePrefix.prefixProgram.length lTail
 have et:=execute_sequence NLAFFTClientCauchyDenseTransposePrefix.prefixProgram
  (sequenceProgram (NLAFFTClientCauchyDensePolynomialStages.leftProgram K)
   (sequenceProgram (NLAFFTClientCauchyDensePolynomialStages.rightProgram K)
    (sequenceProgram (NLAFFTClientCauchyDensePolynomialStages.rhsProgram K) (NLAFFTClientCauchyDenseNodeProductStage.QProgram K))))
  s s0 lTail tp (tl+1+(tr+1+(tw+1+tq))) ep hp0 elTail
 have ht : Halted (preparationProgram K) t:=halted_sequence _ _ lTail hlTail
 have ct : Cached n w r a b U V B output base t:=
  cached_transfer n w r a b U V B output base s4 t c4 (fun _ _=>rfl)
 have prepared : Prepared n w r a b U V B output base s t := by
  refine ⟨ct,?_,?_,?_,?_,?_,?_,?_⟩
  · intro l
    simpa only [t,lTail,rTail,qTail,relocated_memory] using left4 l
  · intro l
    simpa only [t,lTail,rTail,qTail,relocated_memory] using right4 l
  · intro j
    simpa only [t,lTail,rTail,qTail,relocated_memory] using rhs4 j
  · intro i hi
    simpa only [t,lTail,rTail,qTail,relocated_memory] using q4 i hi
  · intro x hx
    simpa only [t,lTail,rTail,qTail,relocated_memory] using raw4 x hx
  · intro i hi
    simpa only [t,lTail,rTail,qTail,relocated_indices] using
     (i4 i hi).trans ((i3 i hi).trans ((i2 i hi).trans ((i1 i hi).trans (i0 i hi))))
  · intro i hi
    simpa only [t,lTail,rTail,qTail,relocated_reals] using
     (r4 i hi).trans ((r3 i hi).trans ((r2 i hi).trans ((r1 i hi).trans (r0 i hi))))
 refine ⟨tp+1+(tl+1+(tr+1+(tw+1+tq))),t,et,ht,?_,prepared⟩
 dsimp only [preparationClock]
 omega

end NLAFFTClientCauchyDensePreparationExecution
end
