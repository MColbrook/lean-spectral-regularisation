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
private theorem source_relocated_left {n r l:ℕ} {D:SourceData n r l} {z:Fin n→ℂ} {a:MachineState} (so:CallSource D z a) (k:ℕ):CallSource D z (relocateState k a):=
  ⟨so.order,so.right,so.left,so.lambda,so.q,so.f,so.sh,so.queries,so.words,so.target⟩
private theorem relocateRows {m n p:ℕ} {M:Matrix (Fin m) (Fin n) ℂ} {f:MachineState} (eq:∀ i j,rawMatrix f.memory (f.indices p) m n i j=M i j) (o:ℕ):
    ∀ i j,rawMatrix (relocateState o f).memory ((relocateState o f).indices p) m n i j=M i j:=fun i j=>eq i j
theorem execute_left_cofactors {n r l:ℕ} (D:SourceData n r l) (z:Fin n→ℂ) (a:MachineState) (pc:a.pc=0)
    (src:CallSource D z a) (away:∀ i j,z i≠D.eigenvals j):
    ∃ (t:ℕ) (f:MachineState) (first second:Fin n→Fin l),execute (singleQuery false) t a=some f ∧ Halted (singleQuery false) f ∧
      t≤NLAFFTClientResolventQueryCofactorProgram.clock false 32 n l r n (a.indices 113707)+16 ∧ CallSource D z f ∧
      (∀ i,maximal (leftSmall D.eigenvals (z i) D.Q D.F D.S).adjugate (first i) (second i)) ∧
      (∀ (i:Fin n) (k:Fin l),rawMatrix f.memory (f.indices 113712) n l i k=(leftSmall D.eigenvals (z i) D.Q D.F D.S).adjugate (first i) k) ∧
      f.indices 113712+2*(n*l)≤f.indices 31 ∧ a.indices 31≤f.indices 31 ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧ (∀ k,56600≤k → k≠113712 → f.indices k=a.indices k) ∧
      ∀ k,41≤k → f.registers k=a.registers k:=by
  obtain ⟨b,pre,hp,mem,reals,cfg,ix⟩:=enter_single_query false a pc
  let c:={b with pc:=0}
  have cm:c.memory=a.memory:=mem
  have hsource:SourceWords D (a.indices 187170) (a.indices 187171) (a.indices 187173) (a.indices 187172) c.memory:=cm.symm ▸ src.words
  have zn:vectorWords n c.memory (a.indices 113707)=z:=cm.symm ▸ src.target
  have nz (j:ℕ) (hj:j<n) (i:ℕ) (hi:i<n):NLAPolynomialDegree.readComplex c.memory (a.indices 113707) j≠NLAPolynomialDegree.readComplex c.memory (a.indices 187170) i:=by
    rw [show NLAPolynomialDegree.readComplex c.memory (a.indices 113707) j=z ⟨j,hj⟩ from congrFun zn ⟨j,hj⟩,
      show NLAPolynomialDegree.readComplex c.memory (a.indices 187170) i=D.eigenvals ⟨i,hi⟩ from congrFun hsource.eigenvalues ⟨i,hi⟩]
    exact away _ _
  obtain ⟨u,h,stage⟩:=NLAFFTClientResolventQueryCofactorRoot.cofactorProgram_correct false 32 n l r n (a.indices 113707) (a.indices 187170)
    (a.indices 187171) (a.indices 187173) (a.indices 187172) (a.indices 31) (by decide) c rfl
    (cfg.order.trans src.order) (cfg.dimension.trans src.left) cfg.pole cfg.first cfg.second cfg.third cfg.start (cfg.inner.trans src.right)
    (cfg.count.trans src.order) cfg.queries src.lambda
    (by simpa [NLAFFTClientResolventQueryProductProgram.productRows,Nat.mul_assoc] using src.q)
    (by simpa [NLAFFTClientResolventQueryProductProgram.productCols,Nat.mul_assoc] using src.f)
    (by simpa [Nat.mul_assoc,Nat.mul_comm n l] using src.sh) src.queries nz
  have choices:=true_left_cofactor_call D hsource stage
  rw [zn] at choices
  obtain ⟨fr,sc,maximal,table⟩:=choices
  obtain ⟨f,ret,hr,fm,rr,result,top,frame⟩:=leave_single_query false {h with pc:=0} rfl
  have ptr:f.indices 113712=vectorBase false 32 n l n (a.indices 31):=result.trans stage.returned.output
  have endAt:f.indices 31=finalEnd false 32 n l n (a.indices 31):=top.trans stage.returned.fullEnd
  have grow:a.indices 31≤f.indices 31:=by rw [endAt];exact (base_le_smallEnd 32 n l n _).trans (smallEnd_le_final false 32 n l n _)
  have memF (x:ℕ) (hx:x<a.indices 31):f.memory x=a.memory x:=(congrFun fm x).trans ((stage.memory x (Or.inl hx)).trans (congrFun cm x))
  have idx (x:ℕ) (hx:56600≤x) (ne:x≠113712):f.indices x=a.indices x:=(frame x (by omega) ne).trans ((stage.indices x hx).trans (ix x (by omega)))
  have S:CallSource D z f:=src.move (fun x hx=>idx x (by simp only [callSourcePorts,List.mem_cons,List.not_mem_nil,or_false] at hx;omega)
    (by simp only [callSourcePorts,List.mem_cons,List.not_mem_nil,or_false] at hx;omega)) grow memF
  have storedRows:∀ (i:Fin n) (k:Fin l),rawMatrix f.memory (f.indices 113712) n l i k=(NLAResolventVectorAlgebra.leftSmall D.eigenvals (z i) D.Q D.F D.S).adjugate (fr i) k:=by
    change f.memory=h.memory at fm
    rw [fm,ptr];exact table
  have rb:=relocateRows (p:=113712) (M:=(fun (i:Fin n) (k:Fin l)=>(leftSmall D.eigenvals (z i) D.Q D.F D.S).adjugate (fr i) k)) storedRows (NLAFFTClientResolventQueryCofactorProgram.cofactorProgram false 32).length
  refine ⟨_,_,fr,sc,execute_sequence _ _ _ _ _ _ _ pre hp (execute_sequence _ _ _ _ _ _ _ stage.execution stage.halted ret),halted_sequence _ _ _ (halted_sequence _ _ _ hr),
    ?_,source_relocated_left (source_relocated_left S _) _,maximal,relocateRows rb _,?_,grow,memF,idx,?_⟩
  · have clock:=stage.clock;omega
  · change f.indices 113712+2*(n*l)≤f.indices 31;rw [ptr,endAt]
    change smallEnd 32 n l n (a.indices 31)+2*(n*l)≤NLASelectedCofactorBatchLayout.finalEnd n l (smallEnd 32 n l n (a.indices 31));simpa only [NLASelectedCofactorBatchLayout.workBase,Nat.mul_assoc] using NLASelectedCofactorBatchLayout.finalEnd_ge_work n l (smallEnd 32 n l n (a.indices 31))
  · intro x hx;exact (congrFun rr x).trans ((stage.reals x hx).trans (congrFun reals x))
end NLARootBatch.Pairing
end
