module

/- Attributed source port of PolynomialArrayInterpolationScalarWork; original pinned source SHA256 2dbe0fe28e954c30dcb7a933505c4388ae53a6f8a48072ef28cc4194ef48f6e7. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayInterpolationDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialArrayInterpolationScalar
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialArrayInterpolationProgram NLAFFTClientPolynomialArrayInterpolationData

theorem interpolation_ready (E L source output row : ℕ) (s : MachineState)
    (hc : Cached E L source output row s) :
    let u := run interpolationAssignments {s with pc:=0}
    u.indices 0=L ∧ u.indices 15=temporaryValues output E L ∧
      u.indices 16=nodeBase output E L ∧ u.indices 17=arena output E L := by
  simp [interpolationAssignments,run,applyAssignment,destination,value,
    hc.points,hc.temporaryValues,hc.nodes,hc.arena,hc.zero]

theorem arena_before_endAddress (k output E L : ℕ) :
    arena output E L ≤ endAddress k output E L := by
  have hWeight := NLAFFTClientPolynomialInterpolationLayout.weightBase_ge k L (arena output E L)
  have hEnd := NLAFFTClientPolynomialInterpolationLayout.endAddress_ge k L (arena output E L)
  dsimp only [NLAFFTClientPolynomialInterpolationLayout.weightedTreeBase] at hEnd
  dsimp only [endAddress]
  omega

theorem interpolation_execute (k E L source output row : ℕ) (hk : 32 ≤ k)
    (values : ℕ → ℂ) (s : MachineState) (hpc : s.pc=address k 4)
    (hc : Cached E L source output row s)
    (hValues : ∀ i<L, NLAPolynomialDegree.readComplex s.memory (temporaryValues output E L) i=values i) :
    ∃ ticks t, execute (arrayProgram k) ticks s=some t ∧ t.pc=address k 6 ∧
      ticks ≤ NLAFFTClientPolynomialInterpolationExecution.interpolationClock k L+7*L+16 ∧
      Cached E L source output row t ∧ arena output E L ≤ t.indices 3116 ∧
      (∀ i<L, NLAPolynomialDegree.readComplex t.memory (t.indices 3116) i=
        (NLAPolynomialInterpolationAlgebra.interpolant L (fun j => (j:ℂ)) values).coeff i) ∧
      (∀ z, z<temporaryValues output E L ∨ endAddress k output E L ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 9760 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let u := run interpolationAssignments {s with pc:=0}
  let ready := callResult k 4 5 u
  obtain ⟨he,hh,hp⟩ := program_correct interpolationAssignments {s with pc:=0} rfl
  have hSetup := execute_call k 4 5 (NLANaturalIndexCode.program interpolationAssignments)
    (by decide) rfl s u hpc interpolationAssignments.length he hh
  obtain ⟨hCount,hValuesBase,hNodeBase,hB⟩ := interpolation_ready E L source output row s hc
  have hReadyMem : ready.memory=s.memory := run_memory interpolationAssignments {s with pc:=0}
  have hReadyReals : ready.registers=s.registers := run_reals interpolationAssignments {s with pc:=0}
  have hReadyHigh (i : ℕ) (hi : 9700 ≤ i) : ready.indices i=s.indices i := by
    change (run interpolationAssignments {s with pc:=0}).indices i=s.indices i
    apply run_index_outside
    simp only [interpolationAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro a ha
    rcases ha with rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega
  obtain ⟨ti,final,hei,hhi,hti,hCountFinal,hLower,hCoeffs,hNodes,hVals,hMem,hIdx,hReals⟩ :=
    NLAFFTClientIntegerNodeInterpolationPointer.program_correct k L (temporaryValues output E L)
      (nodeBase output E L) (arena output E L) hk values {ready with pc:=0} rfl
      hCount hValuesBase hNodeBase hB (by rfl) (by rfl)
      (by simpa only [hReadyMem] using hValues)
  have hCall := execute_call k 5 6 (NLAFFTClientIntegerNodeInterpolation.program k) (by decide) rfl
    ready final rfl ti hei hhi
  have hExec : execute (arrayProgram k) (interpolationAssignments.length+1+(ti+1)) s=
      some (callResult k 5 6 final) := by
    rw [execute_add,hSetup,Option.bind_some]
    exact hCall
  refine ⟨interpolationAssignments.length+1+(ti+1),callResult k 5 6 final,hExec,rfl,?_,?_,hLower,?_,?_,?_,?_⟩
  · simp only [interpolationAssignments,List.length_cons,List.length_nil]
    omega
  · apply cached_transfer E L source output row s _ hc
    intro i hi
    exact (hIdx i (by omega)).trans (hReadyHigh i hi)
  · intro i hi
    have hPow := Nat.le_pow_clog (by decide : 1<2) L
    exact hCoeffs i (by omega)
  · intro z hz
    have hEnd := arena_before_endAddress k output E L
    have hzn : z<nodeBase output E L ∨ nodeBase output E L+2*L ≤ z := by
      rcases hz with h|h
      · left
        dsimp only [nodeBase]
        omega
      · right
        dsimp only [arena] at hEnd
        omega
    have hza : z<arena output E L ∨ endAddress k output E L ≤ z := by
      rcases hz with h|h
      · left
        dsimp only [arena,nodeBase]
        omega
      · exact Or.inr h
    exact (hMem z hzn hza).trans (congrFun hReadyMem z)
  · intro i hi
    exact (hIdx i (by omega)).trans (hReadyHigh i (by omega))
  · intro i hi
    exact (hReals i hi).trans (congrFun hReadyReals i)

end NLAFFTClientPolynomialArrayInterpolationScalar
