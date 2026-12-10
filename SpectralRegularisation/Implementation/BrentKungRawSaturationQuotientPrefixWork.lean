module

public import SpectralRegularisation.Implementation.BrentKungRawSaturationDivisionSetupWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawSaturationQuotientPrefix
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLANaturalIndexCode
  NLABrentKungRawSaturationProgram NLABrentKungRawSaturationSetup NLABrentKungRawSaturationData
  NLABrentKungRawSaturationGcdPrefix NLABrentKungRawSaturationDivisionSetup
  NLABrentKungRawSaturationAlgebra NLABrentKungRawPowerGeometry

/-- The quotient is produced by actual division of the two computed tables.
The removed divisor remains stored for the later common-zero test. -/
theorem quotient_prefix (power NW NV wbase vbase B : ℕ) (hPower : 0 < power)
    (W v : Polynomial ℂ) (hW : W≠0) (hWSupport : W.degree < (NW : WithBot ℕ))
    (hVSupport : v.degree < (NV : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B)
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs NW NV wbase vbase B initial)
    (hWWords : ∀ i < NW,readComplex initial.memory wbase i=W.coeff i)
    (hVWords : ∀ i < NV,readComplex initial.memory vbase i=v.coeff i) :
    let P:=NLAPolynomialRemainderNodeCalls.workCapacity (W.natDegree+1) (computedDivisor W v).natDegree
    ∃ ticks divisorBase frontier final,
      let wb:=frontier+2*((computedDivisor W v).natDegree+1)+2*((computedDivisor W v).natDegree+1)+2*(W.natDegree+1)
      execute (saturationProgram power) ticks initial=some final ∧ final.pc=address power 6 ∧
      Cache NW NV wbase vbase B W.natDegree (powerArena (2^power) NW NV W.natDegree B)
        (workspaceEnd (2^power) NW NV W.natDegree B) final ∧
      final.indices 1024=P ∧ final.indices 1026=wb ∧
      final.indices 27105=(computedDivisor W v).natDegree+1 ∧
      final.indices 27106=divisorBase ∧ final.indices 27107=frontier ∧
      0 < P ∧ P < 2*max 1 (max ((computedDivisor W v).natDegree+1) (W.natDegree+1-(computedDivisor W v).natDegree)) ∧
      (computedModulus W v).degree < (P : WithBot ℕ) ∧
      (∀ i < P,readComplex final.memory (wb+2*P) i=(computedModulus W v).coeff i) ∧
      (∀ i < (computedDivisor W v).natDegree+1,
        readComplex final.memory divisorBase i=(computedDivisor W v).coeff i) ∧
      divisorBase+2*((computedDivisor W v).natDegree+1) ≤ frontier ∧ B ≤ frontier ∧ frontier ≤ wb+2*P ∧
      (∀ x,x < B ∨ wb+10*P+NLAToomRootExecution.scratchWords (2^power) P ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,27200 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ quotientClock power NW NV W.natDegree (computedDivisor W v).natDegree := by
  have hk : 2 ≤ 2^power := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
  obtain ⟨tg,ready,hPriorRun,hPc,hCache,hGCount,hCap,hGWords,hSpan,hGrow,hModulus,hPriorMemory,hPriorIndices,hPriorReals,hPriorClock⟩:=
    gcd_prefix power NW NV wbase vbase B hPower W v hW hWSupport hVSupport hWBefore hVBefore
      initial hpc hInput hWWords hVWords
  let args:=prepared power 4 5 divisionAssignments ready
  have hArgsRun:=setup_execution power 4 5 divisionAssignments (by decide) rfl ready hPc
  have hArgsMem : args.memory=ready.memory:=prepared_memory _ _ _ _ _
  have hArgsCache:=division_cache power NW NV wbase vbase B W.natDegree
    (powerArena (2^power) NW NV W.natDegree B) (workspaceEnd (2^power) NW NV W.natDegree B) ready hCache
  obtain ⟨hN,hUq,hPB,hQB,hA,hDC,hDB,hDA⟩:=division_values W.natDegree B (computedDivisor W v).natDegree
    (ready.indices 15) (ready.indices 18) {ready with pc:=0} hGCount rfl rfl hCache.trueCount hCache.monicBase
  have hWCount : W.natDegree+1 ≤ NW := Nat.succ_le_of_lt ((natDegree_lt_iff_degree_lt hW).mpr hWSupport)
  have hBuffers:=ordered_buffers (2^power) NW NV W.natDegree B hWCount
  have hNormBefore : B+2*(W.natDegree+1) ≤ ready.indices 18 := by
    have h0 : residueBase NW B ≤ nodeArena NW W.natDegree B := by dsimp [nodeArena];omega
    have h1:=hBuffers.1.trans (h0.trans (hBuffers.2.2.1.trans hBuffers.2.2.2))
    omega
  have hLow : B ≤ ready.indices 18 := by omega
  have hNormMono:=normalizedModulus_monic W hW
  have hNormDegree:=normalizedModulus_natDegree W hW
  have hNormSupport : (normalizedModulus W).degree < ((W.natDegree+1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hNormMono.ne_zero,hNormDegree]
    exact_mod_cast Nat.lt_succ_self W.natDegree
  have hDMono:=computedDivisor_monic W v hW
  have hDSupport : (computedDivisor W v).degree < (((computedDivisor W v).natDegree+1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hDMono.ne_zero]
    exact_mod_cast Nat.lt_succ_self (computedDivisor W v).natDegree
  have hDdegree := computed_degrees W v hW
  have hDlt : (computedDivisor W v).natDegree < W.natDegree+1 := by omega
  obtain ⟨td,final,hDivRun,hFinalPc,hP,hWork,hPositive,hUpper,hSupport,hQWords,hDivMemory,hDivIndices,hDivReals,hDivClock⟩:=
    NLABrentKungRawSaturationDivisionCall.division_trace power (W.natDegree+1) ((computedDivisor W v).natDegree+1)
      B (ready.indices 15) (ready.indices 18) hk (normalizedModulus W) (computedDivisor W v)
      hDMono hNormSupport hDSupport hDlt hNormBefore hSpan args rfl hN hUq hPB hQB hA
      (by simpa only [hArgsMem] using hModulus) (by simpa only [hArgsMem] using hGWords)
  let P:=NLAPolynomialRemainderNodeCalls.workCapacity (W.natDegree+1) (computedDivisor W v).natDegree
  let wb:=ready.indices 18+2*((computedDivisor W v).natDegree+1)+2*((computedDivisor W v).natDegree+1)+2*(W.natDegree+1)
  have hEndGrow : ready.indices 18 ≤ wb+10*P+NLAToomRootExecution.scratchWords (2^power) P := by dsimp [wb];omega
  refine ⟨tg+(divisionAssignments.length+1)+td,ready.indices 15,ready.indices 18,final,?_,hFinalPc,?_,hP,hWork,
    (hDivIndices _ (by decide)).trans hDC,(hDivIndices _ (by decide)).trans hDB,
    (hDivIndices _ (by decide)).trans hDA,hPositive,hUpper,hSupport,hQWords,?_,hSpan,hLow,by omega,?_,?_,?_,?_⟩
  · rw [execute_add,execute_add,hPriorRun,Option.bind_some,hArgsRun,Option.bind_some,hDivRun]
  · exact cache_of_frame _ _ _ _ _ _ _ _ args final hArgsCache (fun i hi hu=>hDivIndices i (by omega))
  · intro i hi
    rw [NLAPolynomialPadCopy.readComplex_congr (ready.indices 15) i
      (hDivMemory _ (Or.inl (by omega))) (hDivMemory _ (Or.inl (by omega))),hArgsMem]
    exact hGWords i hi
  · intro x hx
    have hNew : x < ready.indices 18 ∨ wb+10*P+NLAToomRootExecution.scratchWords (2^power) P ≤ x :=
      hx.imp (fun h=>h.trans_le hLow) id
    have hOld : x < B ∨ ready.indices 18 ≤ x := hx.imp id (fun h=>hEndGrow.trans h)
    rw [hDivMemory x hNew,hArgsMem,hPriorMemory x hOld]
  · intro i hi
    exact (hDivIndices i (by omega)).trans ((prepared_index _ _ _ _ _ _
      (by simp [divisionAssignments,destination];omega)).trans (hPriorIndices i hi))
  · intro i hi
    exact (hDivReals i (by omega)).trans ((congrFun (prepared_registers power 4 5 divisionAssignments ready) i).trans
      (hPriorReals i hi))
  · have hClockD : (td : ℝ) ≤ (NLABrentKungRawSaturationDivisionCall.divisionClock power (W.natDegree+1)
        ((computedDivisor W v).natDegree+1) (computedDivisor W v).natDegree : ℝ)+1 := by exact_mod_cast hDivClock
    dsimp only [quotientClock]
    have hClockP : (tg : ℝ) ≤ prefixClock power NW NV W.natDegree := hPriorClock
    push_cast
    linarith

end NLABrentKungRawSaturationQuotientPrefix
end
