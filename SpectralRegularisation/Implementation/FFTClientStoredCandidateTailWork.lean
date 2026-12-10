module

/- Attributed actual stored-vector consumer port of StoredCandidateTailWork; original strict
source SHA256 75ae06405bc14c3977e72a5ba43eb4da5dd61e2da6f8213832a2d1de15184de3. Actual
Cauchy calls use the proved fixed32-capable quotient-FFT backend; internal K is
explicit>=32. All runtime n/r/s, source spans, node injectivities/Away, physical values and
original prefix-only memory/REAL41/Nat58500 frames are retained. Returned scratchStart is
not an above-scratch end bound. -/
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateTailDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientStoredCandidateTail
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode NLAFFTClientCauchyDenseTailData
open NLAFFTClientStoredCandidateGeometry NLAFFTClientStoredCandidateProgram NLAFFTClientStoredCandidateCalls
open NLAFFTClientStoredCandidateData NLAFFTClientStoredCandidateMetadata NLAFFTClientStoredCandidateArguments NLAFFTClientStoredCandidatePrefix
open NLAFFTClientStoredCandidateMatrixPrefix NLAFFTClientStoredCandidateTailData NLAFFTClientStoredCandidateReturn
variable {q R : ℕ}

theorem tail_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
    (n r s lambda z Q C L SH X W B : ℕ) (state : MachineState) (hp : state.pc=address K scheme 6)
    (hCache : Cache n r s lambda z Q C L SH X W B state)
    (hlambda : lambda+2*n ≤ B) (hz : z+2*n ≤ B)
    (hL : L+2*n*s ≤ B) (hSH : SH+2*s*n ≤ B) (hW : W+2*n*n ≤ B)
    (hA : Set.InjOn (readComplex state.memory z) (↑(Finset.range n)))
    (hBnodes : Set.InjOn (readComplex state.memory lambda) (↑(Finset.range n)))
    (hApart : ∀i j : Fin n,readComplex state.memory z i.val≠readComplex state.memory lambda j.val) :
    ∃ticks final,Output K scheme n r s lambda z L SH W B ticks state final := by
  obtain ⟨hBC,hCQ,hQX,hXP,hPR,hRL,hLE⟩:=ordered n r s B
  obtain ⟨hCB,hQB,hXB,hPB,hRB,hLB,hBB⟩:=persistent_bounds n r s B
  have hBP : B ≤ rightProduct n r s B := by omega
  have hBR : B ≤ rightOutput n r s B := by omega
  have hPB' : rightProduct n r s B ≤ scratchBase n r s B := by omega
  have hLB' : leftOutput n r s B ≤ scratchBase n r s B := by omega
  obtain ⟨td,d,hd⟩:=NLAFFTClientStoredCandidateConfiguredDense.configured_dense_execute K scheme hK hq
    6 7 8 n r n z lambda (cofactorTranspose n r s B) (qTranspose n r s B)
    (xTranspose n r s B) (rightProduct n r s B) (scratchBase n r s B) rightAssignments
    (by decide) (by decide) rfl rfl (by simp [rightAssignments,destination]) state hp
    (right_arguments K scheme _ _ _ _ _ _ _ _ _ _ _ _ state hCache)
    (right_sources_before n r s lambda z B hlambda hz) hA hBnodes hApart
  have cd : Cache n r s lambda z Q C L SH X W B d :=
    cache_high_transfer _ _ _ _ _ _ _ _ _ _ _ _ state d hCache (fun i hi=>hd.indices i (by omega))
  obtain ⟨tt,rstate,ht⟩:=NLAFFTClientStoredCandidateConfiguredTranspose.configured_transpose_execute K scheme
    8 9 10 n n (rightProduct n r s B) (rightOutput n r s B) rightTransposeAssignments
    (by decide) (by decide) rfl rfl (by simp [rightTransposeAssignments,destination]) d hd.pc
    (rightTranspose_arguments K scheme _ _ _ _ _ _ _ _ _ _ _ _ d cd)
    (right_transpose_separated n r s B)
  have cr : Cache n r s lambda z Q C L SH X W B rstate :=
    cache_high_transfer _ _ _ _ _ _ _ _ _ _ _ _ d rstate cd (fun i hi=>ht.indices i (by omega))
  have pd : Prefix B state d := by
    intro x hx
    exact hd.memory x (by omega) (Or.inl (by omega))
  have pr : Prefix B state rstate := prefix_trans B state d rstate pd (by
    intro x hx
    exact ht.memory x (Or.inl (by omega)))
  have haR:=injective_prefix B z n state rstate pr hz hA
  have hbR:=injective_prefix B lambda n state rstate pr hlambda hBnodes
  have hapR:=apart_prefix B z lambda n state rstate pr hz hlambda hApart
  obtain ⟨tl,lstate,hl⟩:=NLAFFTClientStoredCandidateConfiguredDense.configured_dense_execute K scheme hK hq
    10 11 12 n s n z lambda L SH W (leftOutput n r s B) (scratchBase n r s B) leftAssignments
    (by decide) (by decide) rfl rfl (by simp [leftAssignments,destination]) rstate ht.pc
    (left_arguments K scheme _ _ _ _ _ _ _ _ _ _ _ _ rstate cr)
    (left_sources_before n r s lambda z L SH W B hlambda hz hL hSH hW) haR hbR hapR
  have cl : Cache n r s lambda z Q C L SH X W B lstate :=
    cache_high_transfer _ _ _ _ _ _ _ _ _ _ _ _ rstate lstate cr (fun i hi=>hl.indices i (by omega))
  let final:=prepared K scheme 12 13 returnAssignments lstate
  have er : execute (candidateProgram K scheme) 13 lstate=some final :=
    setup_execution K scheme 12 13 returnAssignments (by decide) rfl lstate hl.pc
  have hmFinal : final.memory=lstate.memory := prepared_memory K scheme 12 13 returnAssignments lstate
  have pLeft : Prefix (leftOutput n r s B) rstate lstate := by
    intro x hx
    exact hl.memory x (hx.trans_le hLB') (Or.inl hx)
  have hzEq:=nodeVector_prefix B z n state rstate pr hz
  have hlambdaEq:=nodeVector_prefix B lambda n state rstate pr hlambda
  have hLEq:=rawMatrix_prefix B L n s state rstate pr hL
  have hSHEq:=rawMatrix_prefix B SH s n state rstate pr hSH
  have hWEq:=rawMatrix_prefix B W n n state rstate pr hW
  have leftEq : leftValue n s lambda z L SH W rstate.memory=leftValue n s lambda z L SH W state.memory := by
    unfold leftValue
    rw [hzEq,hlambdaEq,hLEq,hSHEq,hWEq]
  refine ⟨td+(tt+(tl+13)),final,?_,rfl,?_,return_correct K scheme _ _ _ _ _ _ _ _ _ _ _ _ lstate cl,?_,?_,?_,?_,?_⟩
  · rw [execute_add,hd.execution,Option.bind_some,execute_add,ht.execution,Option.bind_some,
      execute_add,hl.execution,Option.bind_some]
    exact er
  · have cdClock:=hd.clock
    have ctClock:=ht.clock
    have clClock:=hl.clock
    change td ≤ wholeClock K q R n r n (scratchBase n r s B)+12 at cdClock
    change tt ≤ NLAOrdinaryRectangularTransposeProgram.transposeClock n n+6 at ctClock
    change tl ≤ wholeClock K q R n s n (scratchBase n r s B)+12 at clClock
    omega
  · intro i j
    rw [hmFinal]
    have hi:=row_index_lt n n i.val j.val i.isLt j.isLt
    calc
      readComplex lstate.memory (rightOutput n r s B) (i.val*n+j.val)=
        readComplex rstate.memory (rightOutput n r s B) (i.val*n+j.val):=
          complex_prefix _ (rightOutput n r s B) (n*n) rstate lstate pLeft
            (by simpa only [Nat.mul_assoc] using hRL) _ hi
      _=readComplex d.memory (rightProduct n r s B) (j.val*n+i.val):=ht.words j i
      _=rightValue n r s lambda z B state.memory i j:=hd.words j i
  · intro i j
    rw [hmFinal]
    exact (hl.words i j).trans (congrArg (fun A=>A i j) leftEq)
  · intro x hx hout
    have outD : x<rightProduct n r s B ∨ rightProduct n r s B+2*(n*n) ≤ x := by
      rcases hout with h|h
      · left;omega
      · right;nlinarith
    have outT : x<rightOutput n r s B ∨ rightOutput n r s B+2*n*n ≤ x := by
      rcases hout with h|h
      · left;omega
      · right;omega
    have outL : x<leftOutput n r s B ∨ leftOutput n r s B+2*(n*n) ≤ x := by
      rcases hout with h|h
      · left;omega
      · right;nlinarith
    calc
      final.memory x=lstate.memory x:=congrFun hmFinal x
      _=rstate.memory x:=hl.memory x hx outL
      _=d.memory x:=ht.memory x outT
      _=state.memory x:=hd.memory x hx outD
  · intro i hi
    calc
      final.indices i=lstate.indices i:=by
        apply prepared_high
        intro a ha he
        have hb : ∀a∈returnAssignments,destination a<58500 := by simp [returnAssignments,destination]
        have hba:=hb a ha
        omega
      _=rstate.indices i:=hl.indices i (by omega)
      _=d.indices i:=ht.indices i (by omega)
      _=state.indices i:=hd.indices i (by omega)
  · intro i hi
    calc
      final.registers i=lstate.registers i:=congrFun (prepared_reals K scheme 12 13 returnAssignments lstate) i
      _=rstate.registers i:=hl.reals i (by omega)
      _=d.registers i:=ht.reals i (by omega)
      _=state.registers i:=hd.reals i (by omega)

end NLAFFTClientStoredCandidateTail
