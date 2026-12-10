module

public import SpectralRegularisation.Implementation.RootSeedRootJitterProgramWork
public import SpectralRegularisation.Implementation.RootSeedPolePipelineFramesWork
public import SpectralRegularisation.Implementation.RootSeedExactJitterBoundsWork

@[expose] public section

/-! Executed real-input precision, actual characteristic roots and exact
positive jitter. No precision index, root table, stage trace or cost witness
is an input. The decoded clipped-matrix norm remains an explicit premise. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedRootJitterExecution
open Polynomial DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLAPolynomialDegree NLARootSeedKrylovWordBridge NLARootSeedRowUpdateMachine
  NLARootSeedRootJitterProgram NLARootSeedPolePipelineFrames
open scoped BigOperators Matrix.Norms.L2Operator

theorem coefficient_data_pc {s : MachineState} (h : CoefficientData s) (pc : ℕ) :
    CoefficientData {s with pc:=pc} := by
  exact ⟨h.dimension,h.h_end,h.polynomial_end,h.product_end,h.inverse_end,h.meaning⟩

structure Result (initial final : MachineState) : Prop where
  dimension : final.indices 0=initial.indices 0
  cachedDimension : final.indices 91000=initial.indices 0
  level : final.indices 91010=NLARootSeedRealPrecisionExecution.countLevel initial
  precision : final.indices 4500=precisionBits initial
  step : final.registers 190=(1/2:ℝ)^jitterExponent initial
  positive : 0 < final.registers 190
  total_shift : (initial.indices 0:ℝ)*final.registers 190 ≤ 1/2
  frontier : final.indices 31=final.indices 91051+2*initial.indices 0
  frontier_mono : initial.indices 31 ≤ final.indices 31
  metadata : ∀ i,15 ≤ i → i ≤ 30 → final.indices i=initial.indices i
  savedDelta : final.registers 90000=initial.registers 89
  memory_prefix : ∀ x,x < initial.indices 31 → final.memory x=initial.memory x
  coefficient_data : CoefficientData final
  node_norm : ∀ i : Fin (initial.indices 0),
    ‖readComplex final.memory (final.indices 91051) i‖ ≤ 5/2
  coefficient_error : NLARootResidualCover.coefficientNorm
    (sourcePolynomial initial-∏ i : Fin (initial.indices 0),
      (X-C (readComplex final.memory (final.indices 91051) i))) ≤
        (2:ℝ)^(initial.indices 0)*(1/2:ℝ)^precisionBits initial

theorem rootJitterProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hData : CoefficientData initial) (hd : initial.registers 89 ≠ 0)
    (hNorm : ‖matrixWords (initial.indices 0) (initial.indices 16) initial.memory‖ ≤ 2) :
    ∃ ticks final,execute rootJitterProgram ticks initial=some final ∧ Halted rootJitterProgram final ∧
      final.pc=size ∧ (ticks:ℝ) ≤ timeBudget initial ∧ Result initial final := by
  let n := initial.indices 0
  let L := NLARootSeedRealPrecisionExecution.countLevel initial
  let bits := precisionBits initial
  have hn : 0 < n := by have h := hData.dimension; dsimp [n]; omega
  obtain ⟨a,heA,hhA,hpA,hA⟩ :=
    NLARootSeedRealPrecisionExecution.precisionProgram_correct initial hp hd
  have hAData0 : CoefficientData a := precision_data hData hA
  have hAData : CoefficientData {a with pc:=0} := coefficient_data_pc hAData0 0
  have hABits : a.indices 4500=NLARootSeedActualRootBounds.seedBits (a.indices 0) (a.indices 91010) :=
    precision_bits hA
  have hANorm : ‖matrixWords (a.indices 0) (a.indices 16) a.memory‖ ≤ 2 := by
    rw [hA.dimension,precision_matrix hA]
    exact hNorm
  have hAP : (matrixWords (a.indices 0) (a.indices 16) a.memory).charpoly=sourcePolynomial initial := by
    rw [hA.dimension,precision_matrix hA]
    rfl
  obtain ⟨tb,b,heB,hhB,hpB,hBData,hB,htB⟩ :=
    NLARootSeedCoefficientRootProducer.coefficientRootProgram_correct {a with pc:=0} rfl
      hAData hANorm hABits
  have hRoot : NLARootSeedNormalizedRootExecution.Result n bits
      (sourcePolynomial initial) {a with pc:=0} b := by
    simpa only [hAP,hA.dimension,hA.level,precisionBits,n,bits] using hB
  have hB0 : b.indices 0=n := hRoot.dimension
  have hBcache : b.indices 91000=n :=
    (hRoot.index_frame 91000 (by decide) (by decide) (Or.inl (by decide))).trans hA.cachedDimension
  have hBL : b.indices 91010=L :=
    (hRoot.index_frame 91010 (by decide) (by decide) (Or.inl (by decide))).trans hA.level
  have hA31 : a.indices 31=initial.indices 31 := hA.index_frame 31 (by decide)
  have hBfront : initial.indices 31 ≤ b.indices 31 := by
    rw [hRoot.frontier,hRoot.output]
    change initial.indices 31 ≤ NLARootCirclePreparationProgram.workspaceEnd 2 n (a.indices 31)+2*n
    rw [hA31]
    unfold NLARootCirclePreparationProgram.workspaceEnd
    omega
  obtain ⟨tc,c,heC,hhC,hpC,htC,hC⟩ :=
    NLARootSeedExactJitter.jitterProgram_correct {b with pc:=0} rfl
  have hC0 : c.indices 0=n := hC.dimension.trans hBcache
  have hCcache : c.indices 91000=n :=
    (hC.index_frame 91000 (by decide) (by decide)).trans hBcache
  have hCL : c.indices 91010=L :=
    (hC.index_frame 91010 (by decide) (by decide)).trans hBL
  have hCnodes : c.indices 91051=b.indices 91051 := hC.index_frame 91051 (by decide) (by decide)
  have hC31 : c.indices 31=b.indices 31 := hC.index_frame 31 (by decide) (by decide)
  have hExponent : NLARootSeedExactJitter.exponent {b with pc:=0}=jitterExponent initial := by
    unfold NLARootSeedExactJitter.exponent jitterExponent
    change 64*(b.indices 91000)^2*(b.indices 91010+1)=_
    rw [hBcache,hBL]
  have hStep : c.registers 190=(1/2:ℝ)^jitterExponent initial := hC.step.trans (by rw [hExponent])
  have hShift : (n:ℝ)*c.registers 190 ≤ 1/2 :=
    (NLARootSeedExactJitterBounds.actual_total_shift_le_half n L hn {b with pc:=0} c hBcache hBL hC).2
  have hBData0 : CoefficientData {b with pc:=0} := coefficient_data_pc hBData 0
  have hCData : CoefficientData c := jitter_data hBData0 (hBcache.trans hB0.symm) hC
  have hMem (x : ℕ) (hx : x < initial.indices 31) : c.memory x=initial.memory x := by
    rw [hC.memory]
    exact (hRoot.memory_prefix x (by change x < a.indices 31; rw [hA31]; exact hx)).trans
      (congrFun hA.memory x)
  have hMetadata (i : ℕ) (hi : 15 ≤ i) (hj : i ≤ 30) : c.indices i=initial.indices i := by
    have hJ : i ∉ [93100,93101,93102,93103,93190,93191,93192] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      omega
    have hP : i ∉ NLARootSeedRealPrecisionExecution.modifiedIndices := by
      simp only [NLARootSeedRealPrecisionExecution.modifiedIndices,List.mem_cons,List.not_mem_nil,or_false,not_or]
      omega
    exact (hC.index_frame i (by omega) hJ).trans
      ((hRoot.metadata i hi hj).trans (hA.index_frame i hP))
  have hTimeRoot : (tb:ℝ) ≤ rootBudget initial := by
    dsimp only [rootBudget,precisionBits]
    simpa only [hA.dimension,hA.level,hA31] using htB
  have hTimeJitter : tc ≤ 13*Nat.clog 2 (jitterExponent initial+1)+21 := by
    simpa only [hExponent] using htC
  let ticks := (3*L+23)+1+(tb+1+(tc+1+0))
  have heA0 : execute NLARootSeedRealPrecisionProgram.precisionProgram (3*L+23)
      {initial with pc:=0}=some a := by
    have h : {initial with pc:=0}=initial := by rw [←hp]
    rw [h]
    exact heA
  have hTrace : ChainExecution NLARootSeedRootJitterProgram.sources initial ticks c :=
    ChainExecution.cons _ _ initial a c (3*L+23) _ heA0 hhA
      (ChainExecution.cons _ _ _ _ _ _ _ heB hhB
      (ChainExecution.cons _ _ _ _ _ _ _ heC hhC (ChainExecution.nil c)))
  let final : MachineState := {c with pc:=size}
  refine ⟨ticks,final,chain_executes hTrace hp,root_jitter_halted final rfl,rfl,?_,?_⟩
  · have hticks : ticks=(3*L+23)+tb+tc+3 := by dsimp only [ticks]; omega
    rw [hticks]
    change _ ≤ rootBudget initial+((3*L+23+(13*Nat.clog 2 (jitterExponent initial+1)+21)+3:ℕ):ℝ)
    have hcReal : (tc:ℝ) ≤ ((13*Nat.clog 2 (jitterExponent initial+1)+21:ℕ):ℝ) := by
      exact_mod_cast hTimeJitter
    push_cast at hcReal ⊢
    linarith only [hTimeRoot,hcReal]
  constructor
  · exact hC0
  · exact hCcache
  · exact hCL
  · exact (hC.index_frame 4500 (by decide) (by decide)).trans hRoot.precision
  · exact hStep
  · exact hC.positive
  · exact hShift
  · change c.indices 31=c.indices 91051+2*n
    rw [hC31,hCnodes]
    exact hRoot.frontier
  · exact hBfront.trans (le_of_eq hC31.symm)
  · exact hMetadata
  · exact (hC.real_frame 90000 (by decide) (by decide)).trans
      ((hRoot.real_frame 90000 (by decide)).trans hA.savedDelta)
  · exact hMem
  · exact coefficient_data_pc hCData size
  · intro i
    change ‖readComplex c.memory (c.indices 91051) i‖ ≤ 5/2
    rw [hC.memory,hCnodes]
    exact normalized_word_norm hRoot i
  · change NLARootResidualCover.coefficientNorm
      (sourcePolynomial initial-∏ i : Fin n,(X-C (readComplex c.memory (c.indices 91051) i))) ≤ _
    rw [hC.memory,hCnodes]
    simpa only [bits] using normalized_word_error (initial:={a with pc:=0}) (final:=b) hRoot

end NLARootSeedRootJitterExecution
end
