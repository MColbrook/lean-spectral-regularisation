module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentRowSetupWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentPublishWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentGeometryWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentRowFramesWork

@[expose] public section

/-! One literal target contraction. Conjugated coefficients and both
matrix products are constructed and every source-word/frame obligation
is derived from the two raw source spans, including empty feature sets. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentRowExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAUniformMatrixScheduler NLALocalIterationMixedMomentProgram
open NLALocalIterationMixedMomentExecutionData NLALocalIterationMixedMomentCache
open NLALocalIterationMixedMomentRowSetup NLALocalIterationMixedMomentGeometry

theorem row_chain (n m C G B t : ℕ) (initial : MachineState) (h : RowInputs n m C G B t initial)
    (ht : t<n) (hC : C+2*(n*m) ≤ B) (hG : G+2*(n*(m*m)) ≤ B) :
    ∃ ticks final,ChainExecution bodySources initial ticks final ∧ ticks ≤ bodyBound m ∧
      RowResult n m C G B t initial final := by
  let Q:=conjugateBase n B
  let P:=productBase n m B
  let D:=pairingBase n m B
  let E:=finalEnd n m B
  have hBQ : B ≤ Q:=(layout n m B).1
  have hQP : Q+2*m=P:=rfl
  have hPD : P+2*m=D:=rfl
  have hDE : D+2=E:=rfl
  have hBoundP : B ≤ P:=by omega
  have hOut : B+2*t+2 ≤ Q:=output_end n B t ht
  have hCE:=row_end n m C B t ht hC
  have hGE:=row_end n (m*m) G B t ht hG
  let a:=run conjugateAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,_⟩:=program_correct conjugateAssignments {initial with pc:=0} rfl
  have h0 : RowInputs n m C G B t {initial with pc:=0}:=by exact {h with}
  obtain ⟨haI,haConj,haCounter,haG,haTarget⟩:=conjugate_values h0
  obtain ⟨tq,q,heQ,hhQ,htQ,hq⟩:=NLALocalIterationMixedMomentConjugateLoop.conjugateProgram_correct
    m (C+2*m*t) Q {a with pc:=0} rfl (by exact {haConj with}) haCounter (by omega)
  have hQprotect (i : ℕ) (hi : Protected i) : q.indices i=a.indices i:=
    hq.indices i (by unfold Protected at hi;omega) (by unfold Protected at hi;omega)
  have hqI : RowInputs n m C G B t q:=NLALocalIterationMixedMomentCache.RowInputs.transfer haI hQprotect
  have hCq : q.indices 116061=C+2*m*t:=
    (hq.indices _ (by decide) (by decide)).trans haConj.source
  have hGq : q.indices 116063=G+2*(m*m)*t:=
    (hq.indices _ (by decide) (by decide)).trans haG
  have hTargetQ : q.indices 116064=B+2*t:=
    (hq.indices _ (by decide) (by decide)).trans haTarget
  let b:=run productAssignments {q with pc:=0}
  obtain ⟨heB,hhB,_⟩:=program_correct productAssignments {q with pc:=0} rfl
  have hq0 : RowInputs n m C G B t {q with pc:=0}:=by exact {hqI with}
  obtain ⟨hbI,hmP,hkP,hnP,hKP,hLP,hBP⟩:=product_values hq0 hCq hGq
  obtain ⟨p,heP,hhP,_,_,_,_,_,_,hWordsP,hmPmem,hiP,hrP⟩:=
    NLAGeneralRectangularProductRoot.matrixProgram_correct m 1 m (G+2*(m*m)*t) (C+2*m*t) P
      {b with pc:=0} rfl hmP hkP hnP hKP hLP hBP
      (by simpa only [Nat.mul_assoc] using hGE.trans hBoundP)
      (by simpa only [Nat.mul_one] using hCE.trans hBoundP)
  have hpI : RowInputs n m C G B t p:=NLALocalIterationMixedMomentCache.RowInputs.transfer hbI
    (fun i hi=>hiP i (by unfold Protected at hi;omega))
  let c:=run pairingAssignments {p with pc:=0}
  obtain ⟨heC,hhC,_⟩:=program_correct pairingAssignments {p with pc:=0} rfl
  have hp0 : RowInputs n m C G B t {p with pc:=0}:=by exact {hpI with}
  obtain ⟨hcI,hmD,hkD,hnD,hKD,hLD,hBD⟩:=pairing_values hp0
  obtain ⟨d,heD,hhD,_,_,_,_,_,_,hWordsD,hmDmem,hiD,hrD⟩:=
    NLAGeneralRectangularProductRoot.matrixProgram_correct 1 1 m Q P D {c with pc:=0} rfl
      hmD hkD hnD hKD hLD hBD (by simpa using (show Q+2*m ≤ D by omega)) (by simpa using hPD.le)
  have hdI : RowInputs n m C G B t d:=NLALocalIterationMixedMomentCache.RowInputs.transfer hcI
    (fun i hi=>hiD i (by unfold Protected at hi;omega))
  have hTargetD : d.indices 116064=B+2*t:=
    (hiD _ (by decide)).trans ((product_high pairingAssignments (Or.inr rfl) {p with pc:=0} _ (by decide)).trans
    ((hiP _ (by decide)).trans ((product_high productAssignments (Or.inl rfl) {q with pc:=0} _ (by decide)).trans hTargetQ)))
  let final:=NLALocalIterationMixedMomentPublish.published {d with pc:=0}
  obtain ⟨heF,hhF,_,hWordF,hmF,hiF,hrF⟩:=
    NLALocalIterationMixedMomentPublish.publish_correct {d with pc:=0} rfl hdI.one
  have hmA : a.memory=initial.memory:=run_memory _ _
  have hmB : b.memory=q.memory:=run_memory _ _
  have hmC : c.memory=p.memory:=run_memory _ _
  have hPmem (x : ℕ) (hx : x<P ∨ P+2*m ≤ x) : p.memory x=q.memory x:=
    (hmPmem x (by simpa only [Nat.mul_one] using hx)).trans (congrFun hmB x)
  have hDmem (x : ℕ) (hx : x<D ∨ D+2 ≤ x) : d.memory x=p.memory x:=
    (hmDmem x (by simpa only [Nat.mul_one] using hx)).trans (congrFun hmC x)
  have hQlow (x : ℕ) (hx : x<B) : q.memory x=initial.memory x:=
    (hq.memory x (Or.inl (hx.trans_le hBQ))).trans (congrFun hmA x)
  have hPvalue (k : ℕ) (hk : k<m) : readComplex p.memory P k=
      ∑ l : Fin m,readComplex initial.memory G ((m*m)*t+m*k+l.val)*readComplex initial.memory C (m*t+l.val) := by
    have hw:=hWordsP k hk 0 (by decide)
    simp only [Nat.mul_one,Nat.add_zero] at hw
    rw [product_entry,hmB] at hw
    apply hw.trans
    apply Finset.sum_congr rfl
    intro l _
    rw [complex_prefix initial.memory q.memory B G ((m*m)*t+m*k+l.val) hQlow
      (matrix_entry_end n m G B t k l.val ht hk l.isLt hG),
      complex_prefix initial.memory q.memory B C (m*t+l.val) hQlow (row_entry_end n m C B t l.val ht l.isLt hC)]
  have hConjValue (k : ℕ) (hk : k<m) : readComplex c.memory Q k=
      star (readComplex initial.memory C (m*t+k)) := by
    rw [hmC,complex_prefix q.memory p.memory P Q k (fun x hx=>hPmem x (Or.inl hx)) (by omega)]
    have hw:=hq.words k hk
    rw [hmA,complex_row] at hw
    exact hw
  have hDot : readComplex d.memory D 0=rowForm m C G t initial.memory := by
    have hw:=hWordsD 0 (by decide) 0 (by decide)
    simp only [Nat.zero_mul,Nat.zero_add] at hw
    apply hw.trans
    unfold NLAGeneralRectangularProductWords.entryValue
    simp only [Nat.zero_mul,Nat.zero_add,Nat.mul_one,Nat.add_zero]
    apply Eq.trans _ (quadratic_sum m C G t initial.memory)
    apply Finset.sum_congr rfl
    intro k hk
    have hk:=Finset.mem_range.mp hk
    rw [hConjValue k hk,hmC,hPvalue k hk]
  have hDotReal : d.memory D=(rowForm m C G t initial.memory).re := by
    have h:=congrArg Complex.re hDot
    simpa only [readComplex,Nat.mul_zero,Nat.add_zero] using h
  have hResultWord : readComplex final.memory B t=((rowForm m C G t initial.memory).re:ℂ) := by
    rw [hTargetD,hdI.pairing,hDotReal] at hWordF
    simpa only [complex_slot] using hWordF
  have hPublishMemory : ∀ x : ℕ,x≠B+2*t → x≠B+2*t+1 → final.memory x=d.memory x := by
    simpa only [hTargetD] using hmF
  let ticks:=11+1+(tq+1+(6+1+(NLAGeneralRectangularProductProgram.clock m 1 m+1+
    (6+1+(NLAGeneralRectangularProductProgram.clock 1 1 m+1+(5+1+0))))))
  have hTrace : ChainExecution bodySources initial ticks final :=
    .cons _ _ initial a final 11 _ heA hhA
      (.cons _ _ a q final tq _ heQ hhQ
      (.cons _ _ q b final 6 _ heB hhB
      (.cons _ _ b p final (NLAGeneralRectangularProductProgram.clock m 1 m) _ heP hhP
      (.cons _ _ p c final 6 _ heC hhC
      (.cons _ _ c d final (NLAGeneralRectangularProductProgram.clock 1 1 m) _ heD hhD
      (.cons _ [] d final final 5 0 heF hhF (.nil final)))))))
  refine ⟨ticks,final,hTrace,?_,hResultWord,?_,?_,?_,?_⟩
  · dsimp [ticks]
    unfold bodyBound NLAGeneralRectangularProductProgram.clock
    nlinarith only [htQ]
  · exact NLALocalIterationMixedMomentRowFrames.memory_tail B m t Q P D E initial q p d final hQP hPD hDE
      (fun x hx=>(hq.memory x hx).trans (congrFun hmA x)) hPmem hDmem hPublishMemory
  · intro i hi
    have hLow : 47200 ≤ i:=by unfold Protected at hi;omega
    have hNot : i≠116065:=by unfold Protected at hi;omega
    exact (hiF i hNot).trans ((hiD i hLow).trans
      ((assignment_protected pairingAssignments (Or.inr (Or.inr rfl)) {p with pc:=0} i hi).trans
      ((hiP i hLow).trans ((assignment_protected productAssignments (Or.inr (Or.inl rfl)) {q with pc:=0} i hi).trans
      ((hQprotect i hi).trans (assignment_protected conjugateAssignments (Or.inl rfl) {initial with pc:=0} i hi))))))
  · intro i hi ho
    exact (hiF i (by omega)).trans ((hiD i hi).trans
      ((assignment_indices pairingAssignments (Or.inr (Or.inr rfl)) {p with pc:=0} i hi ho).trans
      ((hiP i hi).trans ((assignment_indices productAssignments (Or.inr (Or.inl rfl)) {q with pc:=0} i hi ho).trans
      ((hq.indices i hi (by omega)).trans (assignment_indices conjugateAssignments (Or.inl rfl) {initial with pc:=0} i hi ho))))))
  · intro i hi
    exact (hrF i hi).trans ((hrD i (by omega)).trans
      ((congrFun (run_reals pairingAssignments {p with pc:=0}) i).trans ((hrP i (by omega)).trans
      ((congrFun (run_reals productAssignments {q with pc:=0}) i).trans ((hq.registers i hi).trans
      (congrFun (run_reals conjugateAssignments {initial with pc:=0}) i))))))

theorem row_correct (n m C G B t : ℕ) (initial : MachineState) (hpc : initial.pc=0)
    (h : RowInputs n m C G B t initial) (ht : t<n)
    (hC : C+2*(n*m) ≤ B) (hG : G+2*(n*(m*m)) ≤ B) :
    ∃ ticks final,execute bodyProgram ticks initial=some final ∧ Halted bodyProgram final ∧
      ticks ≤ bodyBound m ∧ RowResult n m C G B t initial final := by
  obtain ⟨ticks,raw,he,hBound,hr⟩:=row_chain n m C G B t initial h ht hC hG
  refine ⟨ticks,{raw with pc:=bodySize},body_chain_executes initial raw ticks hpc he,
    body_halted _ rfl,hBound,?_⟩
  exact {hr with}

end NLALocalIterationMixedMomentRowExecution
end
