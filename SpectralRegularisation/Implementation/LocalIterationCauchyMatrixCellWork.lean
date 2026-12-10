module

public import SpectralRegularisation.Implementation.LocalIterationCauchyMatrixPrefixWork

@[expose] public section

/-! One actual call at block4 of the fixed matrix-loop program.
The preceding cache/prefix and the ordinary row/column guards derive every
entry input. The checked Entry24 call constructs its scalar/copy traces
internally and exports the computed next frontier and true table entry. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyMatrixCell
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLALocalIterationCauchyWeightsData NLALocalIterationCauchyMatrixData
  NLALocalIterationCauchyMatrixProgram NLALocalIterationCauchyMatrixCache
  NLALocalIterationCauchyMatrixPrefix

/-- Abstract next-pc bridges avoid reducing the closed caller length. -/
theorem call_result_memory (b next : ℕ) (t : MachineState) :
    (callResult b next t).memory=t.memory := rfl
theorem call_result_indices (b next : ℕ) (t : MachineState) :
    (callResult b next t).indices=t.indices := rfl
theorem call_result_registers (b next : ℕ) (t : MachineState) :
    (callResult b next t).registers=t.registers := rfl
theorem call_result_pc (b next : ℕ) (t : MachineState) :
    (callResult b next t).pc=address next := rfl

structure Result (initial before after : MachineState) (α β e : ℕ) : Prop where
  cache : Cache initial α β e after
  next_frontier : after.indices 17=arenaAfter (order initial) (queries initial)
    (scratchBase (order initial) (rightRank initial) (leftRank initial)
      (queries initial) (frontier initial)) (e+1)
  values : ∀ j<queries initial,readComplex after.memory (frontier initial)
    (entryIndex (rightRank initial) (queries initial) α β j)=entryValue initial α β j
  derivatives : ∀ j<queries initial,readComplex after.memory
    (derivativeBase (order initial) (rightRank initial) (leftRank initial)
      (queries initial) (frontier initial))
    (entryIndex (rightRank initial) (queries initial) α β j)=entryDerivative initial α β j
  memory : ∀ x,(x<frontier initial+2*queries initial*e ∨
      frontier initial+2*queries initial*e+2*queries initial ≤ x) →
    (x<derivativeBase (order initial) (rightRank initial) (leftRank initial)
        (queries initial) (frontier initial)+2*queries initial*e ∨
      derivativeBase (order initial) (rightRank initial) (leftRank initial)
        (queries initial) (frontier initial)+2*queries initial*e+2*queries initial ≤ x) →
    (x<arenaAfter (order initial) (queries initial)
      (scratchBase (order initial) (rightRank initial) (leftRank initial)
        (queries initial) (frontier initial)) e ∨
      arenaAfter (order initial) (queries initial)
        (scratchBase (order initial) (rightRank initial) (leftRank initial)
          (queries initial) (frontier initial)) (e+1) ≤ x) →
    after.memory x=before.memory x
  indices : ∀ i,42110 ≤ i → (i<99000 ∨ 99100 ≤ i) →
    (i<112000 ∨ 113000 ≤ i) → after.indices i=before.indices i
  registers : ∀ i,32 ≤ i → after.registers i=before.registers i

theorem cell_correct (initial before : MachineState) (α β e : ℕ)
    (hp : before.pc=address 4) (hb : SourcesBefore initial) (ha : Away initial)
    (hc : Cache initial α β e before) (hPrefix : Prefix initial e before)
    (hα : α<leftRank initial) (hβ : β<rightRank initial)
    (hFlat : e=α*rightRank initial+β) :
    ∃ ticks after,execute matrixProgram ticks before=some after ∧ after.pc=address 5 ∧
      ticks ≤ NLALocalIterationCauchyEntryProgram.clock (order initial) (queries initial)+1 ∧
      Result initial before after α β e := by
  let n:=order initial
  let m:=queries initial
  let r:=rightRank initial
  let s:=leftRank initial
  let B:=frontier initial
  let D:=derivativeBase n r s m B
  let S:=scratchBase n r s m B
  let t0:MachineState:={before with pc:=0}
  have hc0 : Cache initial α β e t0:=hc.transfer (fun _ _=>rfl)
  have hLow : ∀ x,x<frontier initial → t0.memory x=initial.memory x :=
    fun x hx=>hPrefix.memory x (Or.inl hx)
  have he : e<rightRank initial*leftRank initial := by
    rw [hFlat]
    exact NLALocalIterationCauchyMatrixLayout.entry_lt _ _ _ _ hα hβ
  have hBefore:=NLALocalIterationCauchyMatrixEntry.entry_sources_before hc0 hb hα hβ he
  have hAway:=NLALocalIterationCauchyMatrixEntry.entry_away hc0 hb hLow ha
  obtain ⟨tc,raw,heC,hhC,hpC,htC,hC⟩:=
    NLALocalIterationCauchyEntryExecution.entryProgram_correct t0 rfl hBefore hAway
  let after:=callResult 4 5 raw
  have hmAfter : after.memory=raw.memory:=call_result_memory 4 5 raw
  have hiAfter : after.indices=raw.indices:=call_result_indices 4 5 raw
  have hrAfter : after.registers=raw.registers:=call_result_registers 4 5 raw
  have hExecute : execute matrixProgram (tc+1) before=some after:=
    execute_call 4 5 NLALocalIterationCauchyEntryProgram.entryProgram (by decide) rfl
      before raw hp tc heC hhC
  have hCache : Cache initial α β e after:=hc0.transfer (fun i hi=>by
    rcases hi with hi|hi
    all_goals
      exact (congrFun hiAfter i).trans
        (hC.indices i (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (by omega)))
  have hN : NLALocalIterationCauchyEntryData.order t0=n:=hc0.count
  have hM : NLALocalIterationCauchyEntryData.queries t0=m:=hc0.queries
  have hB : NLALocalIterationCauchyEntryData.frontier t0=arenaAfter n m S e:=hc0.arena
  have hV : NLALocalIterationCauchyEntryData.valueTarget t0=B+2*m*e:=hc0.value
  have hD : NLALocalIterationCauchyEntryData.derivativeTarget t0=D+2*m*e:=hc0.derivative
  have hNext : NLALocalIterationScalarCauchyJetProgram.finalEnd n m (arenaAfter n m S e)=
      arenaAfter n m S (e+1):=rfl
  have hClock : tc ≤ NLALocalIterationCauchyEntryProgram.clock n m := by
    simpa only [hN,hM] using htC
  refine ⟨tc+1,after,hExecute,call_result_pc 4 5 raw,Nat.add_le_add_right hClock 1,hCache,?_,?_,?_,?_,?_,?_⟩
  · rw [hiAfter]
    simpa only [hN,hM,hB,hNext] using hC.final_frontier
  · intro j hj
    have hValue:=hC.values j (by simpa only [hM] using hj)
    rw [hV] at hValue
    have hMath:=NLALocalIterationCauchyMatrixEntry.entry_value_transport hc0 hb hLow hα hβ j hj
    have hEntry : readComplex raw.memory (B+2*m*e) j=entryValue initial α β j:=
      hValue.trans hMath
    have hIndex : entryIndex r m α β j=m*e+j := by
      unfold entryIndex
      rw [←hFlat]
      ring
    have hShift : readComplex raw.memory (B+2*m*e) j=readComplex raw.memory B (m*e+j) := by
      simpa only [Nat.mul_assoc] using
        NLALocalIterationCauchyEntryBounds.readComplex_shift raw.memory B (m*e) j
    rw [hmAfter]
    exact (congrArg (readComplex raw.memory B) hIndex).trans (hShift.symm.trans hEntry)
  · intro j hj
    have hDerivative:=hC.derivatives j (by simpa only [hM] using hj)
    rw [hD] at hDerivative
    have hMath:=NLALocalIterationCauchyMatrixEntry.entry_derivative_transport hc0 hb hLow hα hβ j hj
    have hEntry : readComplex raw.memory (D+2*m*e) j=entryDerivative initial α β j:=
      hDerivative.trans hMath
    have hIndex : entryIndex r m α β j=m*e+j := by
      unfold entryIndex
      rw [←hFlat]
      ring
    have hShift : readComplex raw.memory (D+2*m*e) j=readComplex raw.memory D (m*e+j) := by
      simpa only [Nat.mul_assoc] using
        NLALocalIterationCauchyEntryBounds.readComplex_shift raw.memory D (m*e) j
    rw [hmAfter]
    exact (congrArg (readComplex raw.memory D) hIndex).trans (hShift.symm.trans hEntry)
  · intro x hxV hxD hxA
    exact (congrFun hmAfter x).trans (hC.memory x (by simpa only [hV,hM] using hxV)
      (by simpa only [hD,hM] using hxD) (by simpa only [hN,hM,hB,hNext] using hxA))
  · intro i hi h99 hout
    exact (congrFun hiAfter i).trans (hC.indices i hi h99 (by omega) (by omega))
  · intro i hi
    exact (congrFun hrAfter i).trans (hC.registers i hi)

end NLALocalIterationCauchyMatrixCell
end

