module

public import SpectralRegularisation.Implementation.LocalIterationCauchyPointCacheWork
public import SpectralRegularisation.Implementation.LocalIterationScalarCauchyJetLayoutWork

@[expose] public section

/-! Five actual charged stages create contiguous per-query matrices.
No prepared transpose, table value, derivative, allocator or future trace
is supplied; both conservative gather gaps are derived from raw spans. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyPointExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLAUniformMatrixScheduler NLALocalIterationCauchyPointProgram
  NLALocalIterationCauchyPointData NLALocalIterationCauchyPointCache

theorem result_output_pc {initial final : MachineState}
    (h : NLALocalIterationCauchyPointData.Result initial final) (pc : ℕ) :
    NLALocalIterationCauchyPointData.Result initial {final with pc:=pc} :=
  ⟨h.query_count,h.left_rank,h.right_rank,h.value_pointer,h.derivative_pointer,
    h.final_frontier,h.arena,h.values,h.derivatives,h.memory,h.indices,h.registers⟩

theorem pointProgram_correct (initial : MachineState) (hpc : initial.pc=0)
    (hb : SourcesBefore initial) :
    ∃ ticks final,execute pointProgram ticks initial=some final ∧ Halted pointProgram final ∧
      final.pc=size ∧ ticks ≤ clock (queries initial) (rightRank initial) (leftRank initial) ∧
      NLALocalIterationCauchyPointData.Result initial final := by
  let m:=queries initial
  let r:=rightRank initial
  let s:=leftRank initial
  let k:=entries r s
  let B:=frontier initial
  let V:=initial.indices 15
  let D:=initial.indices 16
  let P:=valueBase m B
  let Q:=derivativeBase m r s B
  let E:=finalEnd m r s B
  have hg:=layout_bounds m r s B
  have hPQ : P ≤ Q:=Nat.le_add_right _ _
  have hQE : Q ≤ E:=Nat.le_add_right _ _
  let a:=run saveAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,hpA⟩:=program_correct saveAssignments {initial with pc:=0} rfl
  obtain ⟨ca,hIn⟩:=save_values {initial with pc:=0}
  have hIn0:=inputs_pc hIn 0
  have hSepV : NLAOrdinaryRectangularTransposeData.Separated k m V P := by
    right
    change V+2*m*(k+1) ≤ B+2*m
    have h : V+2*k*m ≤ B:=hb.values
    nlinarith only [h]
  obtain ⟨tv,v,heV,hhV,hpV,htV,hvM,hvK,hvP,hvE,hValues,hmV,hiV,hrV⟩:=
    NLAOrdinaryRectangularTransposeExecution.transposeProgram_correct k m V P hSepV
      {a with pc:=0} rfl hIn0
  have cv : Cache m r s V D B v:=ca.transfer (fun i hi _=>hiV i (by omega))
  let b:=run secondAssignments {v with pc:=0}
  obtain ⟨heB,hhB,hpB⟩:=program_correct secondAssignments {v with pc:=0} rfl
  obtain ⟨cb,hInD⟩:=second_values (t:={v with pc:=0}) (cv.transfer (u:={v with pc:=0}) (fun _ _ _=>rfl))
  have hInD0:=inputs_pc hInD 0
  have hSepD : NLAOrdinaryRectangularTransposeData.Separated k m D Q := by
    right
    have hGuard : D+2*m*(k+1) ≤ P := by
      change D+2*m*(k+1) ≤ B+2*m
      have h : D+2*k*m ≤ B:=hb.derivatives
      nlinarith only [h]
    exact hGuard.trans hPQ
  obtain ⟨td,d,heD,hhD,hpD,htD,hdM,hdK,hdP,hdE,hDerivatives,hmD,hiD,hrD⟩:=
    NLAOrdinaryRectangularTransposeExecution.transposeProgram_correct k m D Q hSepD
      {b with pc:=0} rfl hInD0
  have cd : Cache m r s V D B d:=cb.transfer (fun i hi _=>hiD i (by omega))
  let raw:=run returnAssignments {d with pc:=0}
  obtain ⟨heR,hhR,hpR⟩:=program_correct returnAssignments {d with pc:=0} rfl
  obtain ⟨hM,hS,hR,hP,hQ,hE,hArena⟩:=
    return_values (t:={d with pc:=0}) (cd.transfer (u:={d with pc:=0}) (fun _ _ _=>rfl))
  have hmA : a.memory=initial.memory:=run_memory _ _
  have hmB : b.memory=v.memory:=run_memory _ _
  have hmR : raw.memory=d.memory:=run_memory _ _
  have hLowV (x : ℕ) (hx : x<B) : v.memory x=initial.memory x :=
    (hmV x (Or.inl (hx.trans_le hg.1))).trans (congrFun hmA x)
  have hLowD (x : ℕ) (hx : x<Q) : d.memory x=v.memory x :=
    (hmD x (Or.inl hx)).trans (congrFun hmB x)
  let ticks:=19+1+(tv+1+(4+1+(td+1+(7+1+0))))
  have hTrace : ChainExecution sources initial ticks raw:=
    ChainExecution.cons _ _ initial a raw 19 _ heA hhA
      (ChainExecution.cons _ _ a v raw tv _ heV hhV
      (ChainExecution.cons _ _ v b raw 4 _ heB hhB
      (ChainExecution.cons _ _ b d raw td _ heD hhD
      (ChainExecution.cons _ [] d raw raw 7 0 heR hhR (ChainExecution.nil raw)))))
  have htV' : tv ≤ NLAOrdinaryRectangularTransposeProgram.transposeClock (entries r s) m:=htV
  have htD' : td ≤ NLAOrdinaryRectangularTransposeProgram.transposeClock (entries r s) m:=htD
  have hRaw : NLALocalIterationCauchyPointData.Result initial raw:=by
    refine ⟨hM,hS,hR,hP,hQ,hE,hArena,?_,?_,?_,?_,?_⟩
    · intro j hj e he
      rw [hP,hmR]
      have hIndex : k*j+e<k*m:=by
        have h:=Nat.mul_le_mul_left k (Nat.succ_le_iff.mpr hj)
        nlinarith only [h,he]
      rw [NLAPolynomialProductTreeLeafLoop.readComplex_low_frame v.memory d.memory
        P (k*m) Q hLowD (by simpa only [Nat.mul_assoc] using hg.2.1.le) _ hIndex]
      have hValue : readComplex v.memory P (k*j+e)=readComplex a.memory V (m*e+j):=hValues j hj e he
      rwa [hmA] at hValue
    · intro j hj e he
      rw [hQ,hmR]
      have hValue : readComplex d.memory Q (k*j+e)=readComplex b.memory D (m*e+j):=
        hDerivatives j hj e he
      rw [hValue,hmB]
      have hIndex : m*e+j<k*m:=by
        have h:=Nat.mul_le_mul_left m (Nat.succ_le_iff.mpr he)
        nlinarith only [h,hj]
      exact NLAPolynomialProductTreeLeafLoop.readComplex_low_frame initial.memory v.memory
        D (k*m) B hLowV (by simpa only [Nat.mul_assoc] using hb.derivatives) _ hIndex
    · intro x hx
      rw [hmR]
      have hxD : x<Q ∨ Q+2*k*m ≤ x:=by
        rcases hx with hx|hx
        · exact Or.inl (hx.trans_le (hg.1.trans hPQ))
        · exact Or.inr hx
      have hxV : x<P ∨ P+2*k*m ≤ x:=by
        rcases hx with hx|hx
        · exact Or.inl (hx.trans_le hg.1)
        · exact Or.inr (by rw [hg.2.1];exact hQE.trans hx)
      exact (hmD x hxD).trans ((congrFun hmB x).trans
        ((hmV x hxV).trans (congrFun hmA x)))
    · intro i hi hout
      have hSave : a.indices i=initial.indices i:=by
        apply run_index_outside
        simp [saveAssignments,destination]
        omega
      exact (assignment_frame _ (Or.inr rfl) _ i hi).trans
        ((hiD i (by omega)).trans ((assignment_frame _ (Or.inl rfl) _ i hi).trans
        ((hiV i (by omega)).trans hSave)))
    · intro i hi
      exact (congrFun (run_reals returnAssignments {d with pc:=0}) i).trans
        ((hrD i (by omega)).trans
        ((congrFun (run_reals secondAssignments {v with pc:=0}) i).trans
        ((hrV i (by omega)).trans (congrFun (run_reals saveAssignments {initial with pc:=0}) i))))
  let final:MachineState:={raw with pc:=size}
  refine ⟨ticks,final,chain_executes initial raw ticks hpc hTrace,
    program_halted final rfl,rfl,?_,result_output_pc hRaw size⟩
  change ticks ≤ clock m r s
  dsimp [ticks,clock]
  omega

theorem clock_linear (m r s : ℕ) :
    clock m r s ≤ 42*(entries r s*m+m+1)+35 := by
  have h:=NLAOrdinaryRectangularTransposeExecution.transposeClock_le_linear (entries r s) m
  unfold clock
  omega

end NLALocalIterationCauchyPointExecution
end

