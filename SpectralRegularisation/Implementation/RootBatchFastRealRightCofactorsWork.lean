module

public import SpectralRegularisation.Implementation.RootBatchFastCofactorSourceABIWork
public import SpectralRegularisation.Implementation.RootBatchSeparateCofactorArgumentsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1300000
namespace NLARootBatch.Pairing
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors NLAResolventVectorAlgebra NLASelectedCofactorBatchMeaning
  NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseCanonicalData
  NLAFFTClientResolventQueryCofactorGeometry NLAFFTClientResolventQueryCofactorFrames
private theorem source_relocated_right {n r l:ℕ} {D:SourceData n r l} {z:Fin n→ℂ} {a:MachineState} (so:CallSource D z a) (k:ℕ):CallSource D z (relocateState k a):=
  ⟨so.order,so.right,so.left,so.lambda,so.q,so.f,so.sh,so.queries,so.words,so.target⟩
private theorem relocateRows {m n p:ℕ} {M:Matrix (Fin m) (Fin n) ℂ} {f:MachineState} (eq:∀ i j,rawMatrix f.memory (f.indices p) m n i j=M i j) (o:ℕ):
    ∀ i j,rawMatrix (relocateState o f).memory ((relocateState o f).indices p) m n i j=M i j:=fun i j=>eq i j
theorem execute_right_cofactors {n r l:ℕ} (D:SourceData n r l) (z:Fin n→ℂ) (a:MachineState) (pc:a.pc=0)
    (src:CallSource D z a) (away:∀ i j,z i≠D.eigenvals j):
    ∃ (t:ℕ) (f:MachineState) (first second:Fin n→Fin r),execute (singleQuery true) t a=some f ∧ Halted (singleQuery true) f ∧
      t≤NLAFFTClientResolventQueryCofactorProgram.clock true 32 n r l n (a.indices 113707)+16 ∧ CallSource D z f ∧
      (∀ i,maximal (rightSmall D.eigenvals (z i) D.Q D.F D.S).adjugate (first i) (second i)) ∧
      (∀ (k:Fin r) (i:Fin n),rawMatrix f.memory (f.indices 113711) r n k i=(rightSmall D.eigenvals (z i) D.Q D.F D.S).adjugate k (second i)) ∧
      f.indices 113711+2*(r*n)≤f.indices 31 ∧ a.indices 31≤f.indices 31 ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧ (∀ k,56600≤k → k≠113711 → f.indices k=a.indices k) ∧
      ∀ k,41≤k → f.registers k=a.registers k:=by
  obtain ⟨b,pre,hp,mem,reals,cfg,ix⟩:=enter_single_query true a pc
  let c:={b with pc:=0}
  have cm:c.memory=a.memory:=mem
  have hsource:SourceWords D (a.indices 187170) (a.indices 187171) (a.indices 187173) (a.indices 187172) c.memory:=cm.symm ▸ src.words
  have zn:vectorWords n c.memory (a.indices 113707)=z:=cm.symm ▸ src.target
  have nz (j:ℕ) (hj:j<n) (i:ℕ) (hi:i<n):NLAPolynomialDegree.readComplex c.memory (a.indices 113707) j≠NLAPolynomialDegree.readComplex c.memory (a.indices 187170) i:=by
    rw [show NLAPolynomialDegree.readComplex c.memory (a.indices 113707) j=z ⟨j,hj⟩ from congrFun zn ⟨j,hj⟩,
      show NLAPolynomialDegree.readComplex c.memory (a.indices 187170) i=D.eigenvals ⟨i,hi⟩ from congrFun hsource.eigenvalues ⟨i,hi⟩]
    exact away _ _
  obtain ⟨u,h,stage⟩:=NLAFFTClientResolventQueryCofactorRoot.cofactorProgram_correct true 32 n r l n (a.indices 113707) (a.indices 187170)
    (a.indices 187173) (a.indices 187172) (a.indices 187171) (a.indices 31) (by decide) c rfl
    (cfg.order.trans src.order) (cfg.dimension.trans src.right) cfg.pole cfg.first cfg.second cfg.third cfg.start (cfg.inner.trans src.left)
    (cfg.count.trans src.order) cfg.queries src.lambda
    (by simpa [NLAFFTClientResolventQueryProductProgram.productRows,Nat.mul_assoc] using src.f)
    (by simpa [NLAFFTClientResolventQueryProductProgram.productCols,Nat.mul_assoc] using src.sh)
    (by simpa [Nat.mul_assoc] using src.q) src.queries nz
  have choices:=true_right_cofactor_call D hsource stage
  rw [zn] at choices
  obtain ⟨fr,sc,maximal,table⟩:=choices
  obtain ⟨f,ret,hr,fm,rr,result,top,frame⟩:=leave_single_query true {h with pc:=0} rfl
  have ptr:f.indices 113711=vectorBase true 32 n r n (a.indices 31):=result.trans stage.returned.output
  have endAt:f.indices 31=finalEnd true 32 n r n (a.indices 31):=top.trans stage.returned.fullEnd
  have grow:a.indices 31≤f.indices 31:=by rw [endAt];exact (base_le_smallEnd 32 n r n _).trans (smallEnd_le_final true 32 n r n _)
  have memF (x:ℕ) (hx:x<a.indices 31):f.memory x=a.memory x:=(congrFun fm x).trans ((stage.memory x (Or.inl hx)).trans (congrFun cm x))
  have idx (x:ℕ) (hx:56600≤x) (ne:x≠113711):f.indices x=a.indices x:=(frame x (by omega) ne).trans ((stage.indices x hx).trans (ix x (by omega)))
  have S:CallSource D z f:=src.move (fun x hx=>idx x (by simp only [callSourcePorts,List.mem_cons,List.not_mem_nil,or_false] at hx;omega)
    (by simp only [callSourcePorts,List.mem_cons,List.not_mem_nil,or_false] at hx;omega)) grow memF
  have storedRows:∀ (k:Fin r) (i:Fin n),rawMatrix f.memory (f.indices 113711) r n k i=(NLAResolventVectorAlgebra.rightSmall D.eigenvals (z i) D.Q D.F D.S).adjugate k (sc i):=by
    change f.memory=h.memory at fm
    rw [fm,ptr];exact table
  have rb:=relocateRows (p:=113711) (M:=(fun (k:Fin r) (i:Fin n)=>(rightSmall D.eigenvals (z i) D.Q D.F D.S).adjugate k (sc i))) storedRows (NLAFFTClientResolventQueryCofactorProgram.cofactorProgram true 32).length
  refine ⟨_,_,fr,sc,execute_sequence _ _ _ _ _ _ _ pre hp (execute_sequence _ _ _ _ _ _ _ stage.execution stage.halted ret),halted_sequence _ _ _ (halted_sequence _ _ _ hr),
    ?_,source_relocated_right (source_relocated_right S _) _,maximal,relocateRows rb _,?_,grow,memF,idx,?_⟩
  · have clock:=stage.clock;omega
  · change f.indices 113711+2*(r*n)≤f.indices 31;rw [ptr,endAt]
    simp only [vectorBase,finalEnd,↓reduceIte];nlinarith
  · intro x hx;exact (congrFun rr x).trans ((stage.reals x hx).trans (congrFun reals x))
end NLARootBatch.Pairing
end
