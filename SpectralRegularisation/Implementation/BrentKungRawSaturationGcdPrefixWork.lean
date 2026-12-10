module

public import SpectralRegularisation.Implementation.BrentKungRawSaturationInitializationWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawSaturationGcdPrefix
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLANaturalIndexCode
  NLABrentKungRawSaturationProgram NLABrentKungRawSaturationSetup NLABrentKungRawSaturationData
  NLABrentKungRawSaturationInitialization NLABrentKungRawSaturationGcdCall
  NLABrentKungRawSaturationAlgebra NLABrentKungRawPowerGeometry

/-- From ordinary W/v arrays, execute normalization, the original-degree
power and actual gcd, retaining both divisor and monic W for the quotient. -/
theorem gcd_prefix (power NW NV wbase vbase B : ℕ) (hPower : 0 < power)
    (W v : Polynomial ℂ) (hW : W≠0) (hWSupport : W.degree < (NW : WithBot ℕ))
    (hVSupport : v.degree < (NV : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B)
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs NW NV wbase vbase B initial)
    (hWWords : ∀ i < NW,readComplex initial.memory wbase i=W.coeff i)
    (hVWords : ∀ i < NV,readComplex initial.memory vbase i=v.coeff i) :
    ∃ ticks final,execute (saturationProgram power) ticks initial=some final ∧
      final.pc=address power 4 ∧
      Cache NW NV wbase vbase B W.natDegree (powerArena (2^power) NW NV W.natDegree B)
        (workspaceEnd (2^power) NW NV W.natDegree B) final ∧
      final.indices 0=(computedDivisor W v).natDegree+1 ∧
      final.indices 17=2*((W.natDegree+1)+W.natDegree) ∧
      (∀ i < (computedDivisor W v).natDegree+1,
        readComplex final.memory (final.indices 15) i=(computedDivisor W v).coeff i) ∧
      final.indices 15+2*((computedDivisor W v).natDegree+1) ≤ final.indices 18 ∧
      workspaceEnd (2^power) NW NV W.natDegree B ≤ final.indices 15 ∧
      (∀ i < W.natDegree+1,readComplex final.memory B i=(normalizedModulus W).coeff i) ∧
      (∀ x,x < B ∨ final.indices 18 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,27200 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ (powerAssignments.length+1 : ℕ)+
        (NLABrentKungRawPowerRuntime.rawClock (2^power) NW NV W.natDegree : ℝ)+1+
        (gcdAssignments.length+1 : ℕ)+NLABrentKungInverseRepresentativeCost.gcdClock power W.natDegree+1 := by
  have hk : 2 ≤ 2^power := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
  obtain ⟨ti,ready,hInitialRun,hPc,hReadyInput,hDegree,hBase,hEnd,hMB,hCount,
      hModulus,hWords,hInitialMem,hInitialIndices,hInitialReals,hInitialClock⟩:=
    initial_prefix power NW NV wbase vbase B hk W v hW hWSupport hVSupport hWBefore hVBefore
      initial hpc hInput hWWords hVWords
  let args:=prepared power 2 3 gcdAssignments ready
  have hArgsRun:=setup_execution power 2 3 gcdAssignments (by decide) rfl ready hPc
  have hArgsMem : args.memory=ready.memory:=prepared_memory _ _ _ _ _
  obtain ⟨hCache,hN,hR,hMBase,hRBase,hArena⟩:=gcd_setup_values power NW NV wbase vbase B W.natDegree
    (powerArena (2^power) NW NV W.natDegree B) (workspaceEnd (2^power) NW NV W.natDegree B)
    ready hReadyInput hDegree hMB hCount hBase hEnd
  have hWCount : W.natDegree+1 ≤ NW :=
    Nat.succ_le_of_lt ((natDegree_lt_iff_degree_lt hW).mpr hWSupport)
  have hBuffers:=ordered_buffers (2^power) NW NV W.natDegree B hWCount
  have hNormBefore : B+2*(W.natDegree+1) ≤ workspaceEnd (2^power) NW NV W.natDegree B := by
    calc
      _≤residueBase NW B := hBuffers.1
      _≤nodeArena NW W.natDegree B := by dsimp [nodeArena];omega
      _≤powerArena (2^power) NW NV W.natDegree B := hBuffers.2.2.1
      _≤_ := hBuffers.2.2.2
  have hLow : B ≤ workspaceEnd (2^power) NW NV W.natDegree B := by omega
  have hResidueBefore : powerArena (2^power) NW NV W.natDegree B+2*W.natDegree ≤
      workspaceEnd (2^power) NW NV W.natDegree B := by
    have hMul:=Nat.mul_le_mul_right W.natDegree (show 2 ≤ 335*(2^power)+58 by omega)
    dsimp [workspaceEnd]
    omega
  obtain ⟨tg,final,hGcdRun,hFinalPc,hGCount,hCap,hGWords,hMonic,hSpan,hGrow,hGcdMem,hGcdIndices,hGcdReals,hGcdClock⟩:=
    gcd_trace power B (powerArena (2^power) NW NV W.natDegree B)
      (workspaceEnd (2^power) NW NV W.natDegree B) hPower W v hW args rfl
      hN hR hMBase hRBase hArena hNormBefore hResidueBefore
      (by simpa only [hArgsMem] using hModulus) (by simpa only [hArgsMem] using hWords)
  have hFront : workspaceEnd (2^power) NW NV W.natDegree B ≤ final.indices 18 := by omega
  refine ⟨ti+(gcdAssignments.length+1)+tg,final,?_,hFinalPc,?_,hGCount,hCap,hGWords,hSpan,hGrow,?_,?_,?_,?_,?_⟩
  · rw [execute_add,execute_add,hInitialRun,Option.bind_some,hArgsRun,Option.bind_some,hGcdRun]
  · exact cache_of_frame _ _ _ _ _ _ _ _ args final hCache (fun i hi hu=>hGcdIndices i (by omega))
  · intro i hi
    rw [NLAPolynomialPadCopy.readComplex_congr B i
      (hGcdMem _ (Or.inl (by omega))) (hGcdMem _ (Or.inl (by omega))),hArgsMem]
    exact hModulus i hi
  · intro x hx
    have hNew : x < workspaceEnd (2^power) NW NV W.natDegree B ∨ final.indices 18 ≤ x :=
      hx.imp (fun h=>h.trans_le hLow) id
    have hOld : x < B ∨ workspaceEnd (2^power) NW NV W.natDegree B ≤ x :=
      hx.imp id (fun h=>hFront.trans h)
    rw [hGcdMem x hNew,hArgsMem,hInitialMem x hOld]
  · intro i hi
    exact (hGcdIndices i (by omega)).trans ((prepared_index _ _ _ _ _ _
      (by simp [gcdAssignments,destination];omega)).trans (hInitialIndices i hi))
  · intro i hi
    exact (hGcdReals i hi).trans ((congrFun (prepared_registers power 2 3 gcdAssignments ready) i).trans
      (hInitialReals i (by omega)))
  · have hInitialBound : (ti : ℝ) ≤ (powerAssignments.length+1 : ℕ)+
        (NLABrentKungRawPowerRuntime.rawClock (2^power) NW NV W.natDegree : ℝ)+1 := by exact_mod_cast hInitialClock
    push_cast at hInitialBound ⊢
    linarith

end NLABrentKungRawSaturationGcdPrefix
end
