module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsOutputWork

@[expose] public section

/-! Intended complete physical ordinary-word caller. Its one fixed program
allocates fresh Y/X-transpose/weight arrays, runs the actual translated
marshaller/true sign kernel, packs both real outputs, computes theta,
performs four quadratic products and both in-place coordinate floors.
The second output direction is stored as its ordinary dual row. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirections
open Matrix DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
  NLAIndividualMatrixVector NLAIndividualPhysicalSigns NLAIndividualCoordinateAdjustment
open NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState
  NLAIndividualAllocatedDirectionsExecution
open scoped BigOperators Matrix.Norms.L2Operator

theorem exists_fixed_program :
    ∃ program : Program, ∀ initial : MachineState,
      let n:=initial.indices 0
      let X:=readMatrix initial.memory (initial.indices 110001) n
      let Y:=readMatrix initial.memory (initial.indices 110002) n
      let weights : Fin n → ℝ:=fun i=>initial.memory (initial.indices 110003+i.val)
      initial.pc=0 → 1 ≤ n →
      initial.indices 110001+2*(n*n) ≤ initial.indices 31 →
      initial.indices 110002+2*(n*n) ≤ initial.indices 31 →
      initial.indices 110003+n ≤ initial.indices 31 →
      X*Y=1 → Y*X=1 → (∀ i,0 ≤ weights i) →
      ∃ (ticks : ℕ) (final : MachineState) (k : ℕ),
        let u0:=readVector n final.memory (final.indices 110010)
        let v0:=readVector n final.memory (final.indices 110011)
        let u:=readVector n final.memory (final.indices 110014)
        let vrow:=readVector n final.memory (final.indices 110015)
        execute program ticks initial=some final ∧ Halted program final ∧
        ticks ≤ 20000*(n+1)^2 ∧
        final.indices 0=n ∧ final.indices 4500=initial.indices 4500 ∧
        (∀ i,15 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i) ∧
        (∀ i,90000 ≤ i → (i < 110000 ∨ 112000 ≤ i) → final.indices i=initial.indices i) ∧
        final.indices 110001=initial.indices 110001 ∧
        final.indices 110002=initial.indices 110002 ∧
        final.indices 110003=initial.indices 110003 ∧
        final.indices 31=initial.indices 31+arenaLength n+2*(n*n)+12*n ∧
        final.indices 31 ≤ initial.indices 31+10020*(n+1)^2 ∧
        (final.indices 110010,final.indices 110011,final.indices 110012,
          final.indices 110013,final.indices 110014,final.indices 110015)=
          (initial.indices 31+arenaLength n+2*(n*n),
            initial.indices 31+arenaLength n+2*(n*n)+2*n,
            initial.indices 31+arenaLength n+2*(n*n)+4*n,
            initial.indices 31+arenaLength n+2*(n*n)+6*n,
            initial.indices 31+arenaLength n+2*(n*n)+8*n,
            initial.indices 31+arenaLength n+2*(n*n)+10*n) ∧
        (∀ slot,slot∈[110010,110011,110012,110013,110014,110015] →
          initial.indices 31 ≤ final.indices slot ∧ final.indices slot+2*n ≤ final.indices 31) ∧
        (∀ address,address < initial.indices 31 ∨ final.indices 31 ≤ address →
          final.memory address=initial.memory address) ∧
        final.registers 89=initial.registers 89 ∧
        (∀ r,113 ≤ r → r≠190 → r≠191 → final.registers r=initial.registers r) ∧
        final.registers 190=threshold X Y ∧ 0 < final.registers 190 ∧
        n ≤ (2^k)^2 ∧ (∀ j,j < k → (2^j)^2 < n) ∧ (2^k)^2 < 4*n ∧
        (∀ i : Fin n,
          (u0 i=1/((2*2^k:ℕ):ℂ) ∨ u0 i= -(1/((2*2^k:ℕ):ℂ))) ∧
          (v0 i=1/((2*2^k:ℕ):ℂ) ∨ v0 i= -(1/((2*2^k:ℕ):ℂ)))) ∧
        ‖euclidean u0‖ ≤ 1/2 ∧ ‖euclidean v0‖ ≤ 1/2 ∧
        u=adjustedColumn X Y u0 ∧ vrow=adjustedRow X Y v0 ∧
        readVector n final.memory (final.indices 110012)=Y.mulVec u ∧
        readVector n final.memory (final.indices 110013)=Matrix.vecMul vrow X ∧
        ‖euclidean (u-u0)‖ ≤ 1/(100*(n:ℝ)^2*Real.sqrt (n:ℝ)) ∧
        ‖euclidean (vrow-v0)‖ ≤ 1/(100*(n:ℝ)^2*Real.sqrt (n:ℝ)) ∧
        ‖euclidean u‖ ≤ 1 ∧ ‖euclidean vrow‖ ≤ 1 ∧
        (∀ i,Y.mulVec u i≠0 ∧ Matrix.vecMul vrow X i≠0) ∧
        (∀ i,threshold X Y ≤ ‖Y.mulVec u0 i‖ → Y.mulVec u i=Y.mulVec u0 i) ∧
        (∀ i,threshold X Y ≤ ‖Matrix.vecMul v0 X i‖ →
          Matrix.vecMul vrow X i=Matrix.vecMul v0 X i) ∧
        ((∑ i,weights i)/25 ≤ ∑ i,if ‖basisProjector X Y i‖/(64*(n:ℝ)) ≤
          ‖rowOverlap (basisProjector X Y i) u vrow‖ then weights i else 0) := by
  refine ⟨individualProgram,?_⟩
  intro initial
  dsimp only
  intro hp hn hX hY hW hXY hYX hWeights
  obtain ⟨ticks,final,k,hExec,hHalted,hClock,hResult⟩:=
    program_correct initial hp hn hX hY hW hXY hYX hWeights
  have hP:=hResult.persistent.parameters
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩:=hP.vector_pointers
  have hTuple : (final.indices 110010,final.indices 110011,final.indices 110012,
      final.indices 110013,final.indices 110014,final.indices 110015)=
      (initial.indices 31+arenaLength (initial.indices 0)+2*(initial.indices 0*initial.indices 0),
        initial.indices 31+arenaLength (initial.indices 0)+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0,
        initial.indices 31+arenaLength (initial.indices 0)+2*(initial.indices 0*initial.indices 0)+4*initial.indices 0,
        initial.indices 31+arenaLength (initial.indices 0)+2*(initial.indices 0*initial.indices 0)+6*initial.indices 0,
        initial.indices 31+arenaLength (initial.indices 0)+2*(initial.indices 0*initial.indices 0)+8*initial.indices 0,
        initial.indices 31+arenaLength (initial.indices 0)+2*(initial.indices 0*initial.indices 0)+10*initial.indices 0) := by
    simp only [h0,h1,h2,h3,h4,h5]
  have hThetaPos : 0 < final.registers 190 := by
    rw [hResult.theta]
    exact threshold_positive hn (inputX initial) (inputY initial)
  have hCert:=hResult.physical_certificate
  have hCoords:=hResult.physical_coordinates
  refine ⟨ticks,final,k,hExec,hHalted,hClock,hResult.dimension,hResult.bits,
    hResult.metadata,hResult.persistent.high,
    hP.input 110001 (by simp),hP.input 110002 (by simp),hP.input 110003 (by simp),
    hResult.frontier,hResult.frontier_bound,hTuple,hResult.output_spans,?_,
    hResult.persistent.reals 89 (Or.inl rfl),?_,hResult.theta,hThetaPos,
    hCert.least,hCert.minimal,hCert.small,hCert.entries,hCert.nominal_left,hCert.nominal_right,
    hCert.left_formula,hCert.right_formula,hCoords.1,hCoords.2,
    hCert.left_displacement,hCert.right_displacement,hCert.norm_left,hCert.norm_right,
    hCert.reference_nonzero,hCert.successful_left,hCert.successful_right,hCert.mass⟩
  · intro address hAddress
    apply hResult.persistent.memory
    simpa only [hResult.frontier] using hAddress
  · intro r hr h190 h191
    exact hResult.persistent.reals r (Or.inr ⟨hr,h190,h191⟩)

end NLAIndividualAllocatedDirections
end
