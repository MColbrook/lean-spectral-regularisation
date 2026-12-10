module

/- Attributed actual stored-vector consumer port of StoredCandidatePreparationWork; original
strict source SHA256 47ab9d7f2067c21005ed9fb127e183c1416853dfaa1c2dae759eccb1784a89a7.
Actual Cauchy calls use the proved fixed32-capable quotient-FFT backend; internal K is
explicit>=32. All runtime n/r/s, source spans, node injectivities/Away, physical values and
original prefix-only memory/REAL41/Nat58500 frames are retained. Returned scratchStart is
not an above-scratch end bound. -/
public import SpectralRegularisation.Implementation.FFTClientStoredCandidatePrefixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientStoredCandidatePreparation
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientStoredCandidateGeometry NLAFFTClientStoredCandidateProgram NLAFFTClientStoredCandidateCalls
open NLAFFTClientStoredCandidateData NLAFFTClientStoredCandidateMetadata NLAFFTClientStoredCandidateArguments NLAFFTClientStoredCandidatePrefix
variable {q R : ℕ}

structure Output (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (n r s lambda z Q C L SH X W B ticks : ℕ) (initial final : MachineState) : Prop where
  execution : execute (candidateProgram K scheme) ticks initial=some final
  pc : final.pc=address K scheme 6
  clock : ticks ≤ NLAOrdinaryRectangularTransposeProgram.transposeClock r n+
    NLAOrdinaryRectangularTransposeProgram.transposeClock n r+
    NLAOrdinaryRectangularTransposeProgram.transposeClock n n+50
  cached : Cache n r s lambda z Q C L SH X W B final
  cofactorWords : ∀i : Fin n,∀j : Fin r,
    readComplex final.memory (cofactorTranspose n r s B) (i.val*r+j.val)=
      readComplex initial.memory C (j.val*n+i.val)
  qWords : ∀i : Fin r,∀j : Fin n,
    readComplex final.memory (qTranspose n r s B) (i.val*n+j.val)=
      readComplex initial.memory Q (j.val*r+i.val)
  xWords : ∀i j : Fin n,
    readComplex final.memory (xTranspose n r s B) (i.val*n+j.val)=
      readComplex initial.memory X (j.val*n+i.val)
  memory : ∀x,(x<B ∨ xTranspose n r s B+2*n*n ≤ x) → final.memory x=initial.memory x
  indices : ∀i,58500 ≤ i → final.indices i=initial.indices i
  reals : ∀i,41 ≤ i → final.registers i=initial.registers i

theorem preparation_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (n r s lambda z Q C L SH X W B : ℕ) (state : MachineState) (hp : state.pc=0)
    (hInput : Inputs n r s lambda z Q C L SH X W B state)
    (hC : C+2*r*n ≤ B) (hQ : Q+2*n*r ≤ B) (hX : X+2*n*n ≤ B) :
    ∃ticks final,Output K scheme n r s lambda z Q C L SH X W B ticks state final := by
  obtain ⟨hBC,hCQ,hQX,hXP,hPR,hRL,hLE⟩:=ordered n r s B
  have hBQT : B ≤ qTranspose n r s B := by omega
  have hBXT : B ≤ xTranspose n r s B := by omega
  have hQT_XT : qTranspose n r s B ≤ xTranspose n r s B := by omega
  obtain ⟨sepC,sepQ,sepX⟩:=original_transposes_separated n r s C Q X B hC hQ hX
  let a0:=prepared K scheme 0 1 layoutAssignments state
  have e0 : execute (candidateProgram K scheme) 29 state=some a0 :=
    setup_execution K scheme 0 1 layoutAssignments (by decide) rfl state (by simpa [address] using hp)
  have ca0 : Cache n r s lambda z Q C L SH X W B a0 := cache_initialized K scheme _ _ _ _ _ _ _ _ _ _ _ _ state hInput
  obtain ⟨tc,c,hc⟩:=NLAFFTClientStoredCandidateTransposeStage.transpose_execute K scheme 1 2 r n C
    (cofactorTranspose n r s B) (by decide) rfl a0 rfl
    (cofactor_arguments K scheme _ _ _ _ _ _ _ _ _ _ _ _ state hInput) sepC
  have cc : Cache n r s lambda z Q C L SH X W B c :=
    cache_high_transfer _ _ _ _ _ _ _ _ _ _ _ _ a0 c ca0 (fun i hi=>hc.indices i (by omega))
  let aq:=prepared K scheme 2 3 qAssignments c
  have eq : execute (candidateProgram K scheme) 5 c=some aq :=
    setup_execution K scheme 2 3 qAssignments (by decide) rfl c hc.pc
  have caq : Cache n r s lambda z Q C L SH X W B aq :=
    cache_prepared K scheme _ _ _ _ _ _ _ _ _ _ _ _ 2 3 qAssignments c cc (Or.inl rfl)
  obtain ⟨tq,qstate,hq⟩:=NLAFFTClientStoredCandidateTransposeStage.transpose_execute K scheme 3 4 n r Q
    (qTranspose n r s B) (by decide) rfl aq rfl
    (q_arguments K scheme _ _ _ _ _ _ _ _ _ _ _ _ c cc) sepQ
  have cq : Cache n r s lambda z Q C L SH X W B qstate :=
    cache_high_transfer _ _ _ _ _ _ _ _ _ _ _ _ aq qstate caq (fun i hi=>hq.indices i (by omega))
  let ax:=prepared K scheme 4 5 xAssignments qstate
  have ex : execute (candidateProgram K scheme) 5 qstate=some ax :=
    setup_execution K scheme 4 5 xAssignments (by decide) rfl qstate hq.pc
  have cax : Cache n r s lambda z Q C L SH X W B ax :=
    cache_prepared K scheme _ _ _ _ _ _ _ _ _ _ _ _ 4 5 xAssignments qstate cq (Or.inr (Or.inl rfl))
  obtain ⟨tx,xstate,hx⟩:=NLAFFTClientStoredCandidateTransposeStage.transpose_execute K scheme 5 6 n n X
    (xTranspose n r s B) (by decide) rfl ax rfl
    (x_arguments K scheme _ _ _ _ _ _ _ _ _ _ _ _ qstate cq) sepX
  have cx : Cache n r s lambda z Q C L SH X W B xstate :=
    cache_high_transfer _ _ _ _ _ _ _ _ _ _ _ _ ax xstate cax (fun i hi=>hx.indices i (by omega))
  have pc : Prefix B state c := prefix_trans B state a0 c
    (prepared_prefix K scheme 0 1 B layoutAssignments state)
    (prefix_mono B _ a0 c (transpose_prefix K scheme _ _ _ _ _ _ _ _ hc) hBC)
  have pqArgs : Prefix B state aq := prefix_trans B state c aq pc
    (prepared_prefix K scheme 2 3 B qAssignments c)
  have pq : Prefix B state qstate := prefix_trans B state aq qstate pqArgs
    (prefix_mono B _ aq qstate (transpose_prefix K scheme _ _ _ _ _ _ _ _ hq) hBQT)
  have pxArgs : Prefix B state ax := prefix_trans B state qstate ax pq
    (prepared_prefix K scheme 4 5 B xAssignments qstate)
  have pcq : Prefix (qTranspose n r s B) c qstate := prefix_trans _ c aq qstate
    (prepared_prefix K scheme 2 3 _ qAssignments c) (transpose_prefix K scheme _ _ _ _ _ _ _ _ hq)
  have pqx : Prefix (xTranspose n r s B) qstate xstate := prefix_trans _ qstate ax xstate
    (prepared_prefix K scheme 4 5 _ xAssignments qstate) (transpose_prefix K scheme _ _ _ _ _ _ _ _ hx)
  have pcx : Prefix (qTranspose n r s B) c xstate := prefix_trans _ c qstate xstate pcq
    (prefix_mono _ _ qstate xstate pqx hQT_XT)
  refine ⟨29+(tc+(5+(tq+(5+tx)))),xstate,?_,hx.pc,?_,cx,?_,?_,?_,?_,?_,?_⟩
  · rw [execute_add,e0,Option.bind_some,execute_add,hc.execution,Option.bind_some,
      execute_add,eq,Option.bind_some,execute_add,hq.execution,Option.bind_some,
      execute_add,ex,Option.bind_some]
    exact hx.execution
  · have hcClock:=hc.clock
    have hqClock:=hq.clock
    have hxClock:=hx.clock
    omega
  · intro i j
    have hi:=row_index_lt n r i.val j.val i.isLt j.isLt
    have e:=complex_prefix _ (cofactorTranspose n r s B) (n*r) c xstate pcx
      (by simpa only [Nat.mul_assoc] using hCQ) _ hi
    exact e.trans ((hc.words j i).trans (by rw [show a0.memory=state.memory from prepared_memory K scheme 0 1 layoutAssignments state]))
  · intro i j
    have hi:=row_index_lt r n i.val j.val i.isLt j.isLt
    have e:=complex_prefix _ (qTranspose n r s B) (r*n) qstate xstate pqx
      (by nlinarith only [hQX]) _ hi
    exact e.trans ((hq.words j i).trans (complex_prefix B Q (n*r) state aq pqArgs
      (by simpa only [Nat.mul_assoc] using hQ) _ (row_index_lt n r j.val i.val j.isLt i.isLt)))
  · intro i j
    exact (hx.words j i).trans (complex_prefix B X (n*n) state ax pxArgs
      (by simpa only [Nat.mul_assoc] using hX) _ (row_index_lt n n j.val i.val j.isLt i.isLt))
  · intro x hout
    have oC : x<cofactorTranspose n r s B ∨ cofactorTranspose n r s B+2*r*n ≤ x := by
      rcases hout with h|h
      · left;omega
      · right;nlinarith
    have oQ : x<qTranspose n r s B ∨ qTranspose n r s B+2*n*r ≤ x := by
      rcases hout with h|h
      · left;omega
      · right;omega
    have oX : x<xTranspose n r s B ∨ xTranspose n r s B+2*n*n ≤ x := by
      rcases hout with h|h
      · left;omega
      · exact Or.inr h
    calc
      xstate.memory x=ax.memory x:=hx.memory x oX
      _=qstate.memory x:=congrFun (prepared_memory K scheme 4 5 xAssignments qstate) x
      _=aq.memory x:=hq.memory x oQ
      _=c.memory x:=congrFun (prepared_memory K scheme 2 3 qAssignments c) x
      _=a0.memory x:=hc.memory x oC
      _=state.memory x:=congrFun (prepared_memory K scheme 0 1 layoutAssignments state) x
  · intro i hi
    calc
      xstate.indices i=ax.indices i:=hx.indices i (by omega)
      _=qstate.indices i:=setting_high K scheme 4 5 xAssignments qstate (Or.inr (Or.inr (Or.inl rfl))) i hi
      _=aq.indices i:=hq.indices i (by omega)
      _=c.indices i:=setting_high K scheme 2 3 qAssignments c (Or.inr (Or.inl rfl)) i hi
      _=a0.indices i:=hc.indices i (by omega)
      _=state.indices i:=setting_high K scheme 0 1 layoutAssignments state (Or.inl rfl) i hi
  · intro i hi
    calc
      xstate.registers i=ax.registers i:=hx.reals i (by omega)
      _=qstate.registers i:=congrFun (prepared_reals K scheme 4 5 xAssignments qstate) i
      _=aq.registers i:=hq.reals i (by omega)
      _=c.registers i:=congrFun (prepared_reals K scheme 2 3 qAssignments c) i
      _=a0.registers i:=hc.reals i (by omega)
      _=state.registers i:=congrFun (prepared_reals K scheme 0 1 layoutAssignments state) i

end NLAFFTClientStoredCandidatePreparation
