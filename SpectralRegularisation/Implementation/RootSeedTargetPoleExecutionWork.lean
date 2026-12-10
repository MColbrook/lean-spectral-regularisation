module

public import SpectralRegularisation.Implementation.RootSeedTargetPoleProgramWork

@[expose] public section

/-! Actual characteristic-root approximation, exact positive jitter,
complex sorting, and target polynomial. All intermediate executions are
constructed internally from ordinary initial coefficient data. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTargetPoleExecution
open Polynomial DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLAPolynomialDegree NLARootSeedKrylovWordBridge NLARootSeedRowUpdateMachine
  NLARootSeedTargetPoleProgram NLARootSeedTargetProductProgram
  NLARootSeedRootJitterProgram NLARootSeedRootJitterExecution
  NLAComplexSelectionMemory
open scoped BigOperators Matrix.Norms.L2Operator

theorem target_polynomial_pc (s : MachineState) (pc : ℕ) :
    targetPolynomial {s with pc:=pc}=targetPolynomial s := rfl

theorem target_polynomial_retained {initial final : MachineState}
    (h : NLARootSeedTargetProductExecution.Result initial final) :
    targetPolynomial final=targetPolynomial initial := by
  unfold targetPolynomial NLAPolynomialProductTreeProduct.pointProduct
  rw [h.dimension,h.nodes_pointer]
  apply Finset.prod_congr rfl
  intro j hj
  change X-C (readComplex final.memory (initial.indices 91051) j)=
    X-C (readComplex initial.memory (initial.indices 91051) j)
  rw [h.original_nodes j (Finset.mem_range.mp hj)]

structure Result (initial final : MachineState) : Prop where
  dimension : final.indices 0=initial.indices 0
  cachedDimension : final.indices 91000=initial.indices 0
  level : final.indices 91010=NLARootSeedRealPrecisionExecution.countLevel initial
  precision : final.indices 4500=precisionBits initial
  step : final.registers 190=(1/2:ℝ)^jitterExponent initial
  positive : 0 < final.registers 190
  metadata : ∀ i,15 ≤ i → i ≤ 30 → final.indices i=initial.indices i
  savedDelta : final.registers 90000=initial.registers 89
  frontier_mono : initial.indices 31 ≤ final.indices 31
  nodes_end : final.indices 91051+2*initial.indices 0 ≤ final.indices 31
  memory_prefix : ∀ x,x < initial.indices 31 → final.memory x=initial.memory x
  coefficient_data : CoefficientData final
  charpoly : (matrixWords (final.indices 0) (final.indices 16) final.memory).charpoly=sourcePolynomial initial
  monic : (targetPolynomial final).Monic
  degree : (targetPolynomial final).natDegree=initial.indices 0
  coefficients : ∀ j,j ≤ initial.indices 0 →
    readComplex final.memory (final.indices 91050) j=(targetPolynomial final).coeff j
  node_norm : ∀ i : Fin (initial.indices 0),‖readComplex final.memory (final.indices 91051) i‖ ≤ 3
  node_strictMono : StrictMono (fun i : Fin (initial.indices 0)=>
    (readComplex final.memory (final.indices 91051) i).re)
  node_injective : Function.Injective (fun i : Fin (initial.indices 0)=>
    readComplex final.memory (final.indices 91051) i)
  node_gap : ∀ i j : Fin (initial.indices 0),i ≠ j →
    (1/2:ℝ)^jitterExponent initial ≤ ‖readComplex final.memory (final.indices 91051) i-
      readComplex final.memory (final.indices 91051) j‖
  coefficient_error : NLARootResidualCover.coefficientNorm (sourcePolynomial initial-targetPolynomial final) ≤
    (2:ℝ)^(initial.indices 0)*(1/2:ℝ)^precisionBits initial+
      (initial.indices 0:ℝ)^2*(1/2:ℝ)^jitterExponent initial*(4:ℝ)^(initial.indices 0)

theorem targetPoleProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hData : CoefficientData initial) (hd : initial.registers 89 ≠ 0)
    (hNorm : ‖matrixWords (initial.indices 0) (initial.indices 16) initial.memory‖ ≤ 2) :
    ∃ ticks final,execute targetPoleProgram ticks initial=some final ∧ Halted targetPoleProgram final ∧
      final.pc=NLARootSeedTargetPoleProgram.size ∧
      (ticks:ℝ) ≤ NLARootSeedTargetPoleProgram.timeBudget initial ∧ Result initial final := by
  let n := initial.indices 0
  obtain ⟨ta,a,heA,hhA,hpA,htA,hA⟩ := rootJitterProgram_correct initial hp hData hd hNorm
  have hA0 : a.indices 0=n := hA.dimension
  have hBeforeA : a.indices 91051+2*a.indices 0 ≤ a.indices 31 := by rw [hA0,hA.frontier]
  obtain ⟨tb,b,heB,hhB,hpB,htB,hB⟩ :=
    NLAComplexSortShiftAllocated.allocatedProgram_correct {a with pc:=0} rfl hBeforeA
  have hB0 : b.indices 0=n := hB.dimension.trans hA0
  have hBeforeB : b.indices 91051+2*b.indices 0 ≤ b.indices 31 := by
    rw [hB.dimension,hB.nodes,hB.frontier]
    omega
  obtain ⟨tc,c,heC,hhC,hpC,htC,hC⟩ :=
    NLARootSeedTargetProductExecution.targetProgram_correct {b with pc:=0} rfl hBeforeB
  have hC0 : c.indices 0=n := hC.dimension.trans hB0
  have hAData : CoefficientData {a with pc:=0} := coefficient_data_pc hA.coefficient_data 0
  have hBData : CoefficientData b := NLARootSeedTargetProductData.allocated_coefficient_data_preserved hAData hB
  have hBData0 : CoefficientData {b with pc:=0} := coefficient_data_pc hBData 0
  have hCData : CoefficientData c := NLARootSeedTargetProductData.coefficient_data_preserved hBData0 hC
  have hRa : ∀ j : Fin (a.indices 0),‖word a.memory (a.indices 91051) j‖ ≤ 5/2 := by
    rw [hA.dimension]
    exact hA.node_norm
  have hSa : (a.indices 0:ℝ)*a.registers 190 ≤ 1/2 := by
    simpa only [hA.dimension] using hA.total_shift
  have hEa : NLARootResidualCover.coefficientNorm (sourcePolynomial initial-
      ∏ j : Fin (a.indices 0),(X-C (word a.memory (a.indices 91051) j))) ≤
        (2:ℝ)^(a.indices 0)*(1/2:ℝ)^precisionBits initial := by
    rw [hA.dimension]
    exact hA.coefficient_error
  have hBError := NLARootSeedTargetProductData.allocated_target_error hB hA.positive.le hRa hSa
    (sourcePolynomial initial) ((2:ℝ)^(a.indices 0)*(1/2:ℝ)^precisionBits initial) hEa
  have hPoly : targetPolynomial c=targetPolynomial b :=
    target_polynomial_retained (initial:={b with pc:=0}) (final:=c) hC
  have hCFront : b.indices 31 ≤ c.indices 31 :=
    NLARootSeedTargetProductData.frontier_mono (initial:={b with pc:=0}) (final:=c) hC
  have hNode (i : Fin n) : readComplex c.memory (c.indices 91051) i=
      readComplex b.memory (b.indices 91051) i := by
    rw [hC.nodes_pointer]
    exact hC.original_nodes i (by change i.val < b.indices 0; rw [hB0]; exact i.isLt)
  have hBStrict : StrictMono (fun i : Fin (a.indices 0)=>(word b.memory (b.indices 91051) i).re) := by
    intro i j hij
    change (word b.memory (b.indices 91051) i).re < (word b.memory (b.indices 91051) j).re
    rw [hB.actual_nodes_word i,hB.actual_nodes_word j]
    exact NLARootSeedOrderedShift.real_strictMono _ _ hA.positive hB.ordered hij
  have hBStrictN : StrictMono (fun i : Fin n=>(readComplex b.memory (b.indices 91051) i).re) := by
    rw [hA0] at hBStrict
    exact hBStrict
  have hBInj : Function.Injective (fun i : Fin n=>readComplex b.memory (b.indices 91051) i) := by
    have h : Function.Injective (fun i : Fin (a.indices 0)=>word b.memory (b.indices 91051) i) :=
      hB.actual_nodes_injective hA.positive
    rw [hA0] at h
    exact h
  have hBNorm : ∀ i : Fin n,‖readComplex b.memory (b.indices 91051) i‖ ≤ 3 := by
    have h : ∀ i : Fin (a.indices 0),‖word b.memory (b.indices 91051) i‖ ≤ 3 :=
      hB.actual_nodes_norm hA.positive.le hRa hSa
    rw [hA0] at h
    exact h
  have hBGap : ∀ i j : Fin n,i ≠ j → (1/2:ℝ)^jitterExponent initial ≤
      ‖readComplex b.memory (b.indices 91051) i-readComplex b.memory (b.indices 91051) j‖ := by
    have h : ∀ i j : Fin (a.indices 0),i ≠ j → a.registers 190 ≤
        ‖word b.memory (b.indices 91051) i-word b.memory (b.indices 91051) j‖ :=
      hB.actual_nodes_gap hA.positive.le
    rw [hA0,hA.step] at h
    exact h
  have hABFront : initial.indices 31 ≤ b.indices 31 := hA.frontier_mono.trans hB.frontier_mono
  have hFront : initial.indices 31 ≤ c.indices 31 :=
    hABFront.trans hCFront
  have hMem (x : ℕ) (hx : x < initial.indices 31) : c.memory x=initial.memory x :=
    (hC.memory_frame x (Or.inl (lt_of_lt_of_le hx hABFront))).trans
      ((hB.prefix x (lt_of_lt_of_le hx hA.frontier_mono)).trans (hA.memory_prefix x hx))
  have hMetadata (i : ℕ) (hi : 15 ≤ i) (hj : i ≤ 30) : c.indices i=initial.indices i :=
    (hC.metadata i hi hj).trans
      ((hB.metadata i (by omega) (by omega) (by omega) (by omega)).trans (hA.metadata i hi hj))
  have hMatrix : matrixWords n (initial.indices 16) c.memory=
      matrixWords n (initial.indices 16) initial.memory :=
    NLARootSeedInverseMachine.matrix_below n (initial.indices 16) (initial.indices 31)
      initial c hData.h_end hMem
  have hStep : c.registers 190=(1/2:ℝ)^jitterExponent initial :=
    (hC.real_frame 190 (by decide)).trans (hB.step.trans hA.step)
  have hClockB : tb ≤ 8*n^2+44*n+41 := by simpa only [hA0] using htB
  have hClockC : tc ≤ NLAPolynomialProductTreeRootExecution.treeClock 2 n+56 := by
    simpa only [hB0] using htC
  let ticks := ta+1+(tb+1+(tc+1+0))
  have heA0 : execute NLARootSeedRootJitterProgram.rootJitterProgram ta {initial with pc:=0}=some a := by
    have h : {initial with pc:=0}=initial := by rw [←hp]
    rw [h]
    exact heA
  have hTrace : ChainExecution NLARootSeedTargetPoleProgram.sources initial ticks c :=
    ChainExecution.cons _ _ initial a c ta _ heA0 hhA
      (ChainExecution.cons _ _ _ _ _ _ _ heB hhB
      (ChainExecution.cons _ _ _ _ _ _ _ heC hhC (ChainExecution.nil c)))
  let final : MachineState := {c with pc:=NLARootSeedTargetPoleProgram.size}
  have hFinalPoly : targetPolynomial final=targetPolynomial c :=
    target_polynomial_pc c NLARootSeedTargetPoleProgram.size
  refine ⟨ticks,final,NLARootSeedTargetPoleProgram.chain_executes hTrace hp,
    target_pole_halted final rfl,rfl,?_,?_⟩
  · have hticks : ticks=ta+tb+tc+3 := by dsimp only [ticks]; omega
    have hBC : tb+tc+3 ≤ 8*n^2+44*n+41+
        (NLAPolynomialProductTreeRootExecution.treeClock 2 n+56)+3 := by omega
    have hBCReal : ((tb+tc+3:ℕ):ℝ) ≤
        ((8*n^2+44*n+41+(NLAPolynomialProductTreeRootExecution.treeClock 2 n+56)+3:ℕ):ℝ) := by
      exact_mod_cast hBC
    rw [hticks]
    change _ ≤ NLARootSeedRootJitterProgram.timeBudget initial+
      ((8*n^2+44*n+41+(NLAPolynomialProductTreeRootExecution.treeClock 2 n+56)+3:ℕ):ℝ)
    push_cast at hBCReal ⊢
    linarith only [htA,hBCReal]
  constructor
  · exact hC0
  · exact (hC.index_frame 91000 (by decide) (by decide) (Or.inl (by decide))).trans
      ((hB.metadata 91000 (by decide) (by decide) (by decide) (by decide)).trans hA.cachedDimension)
  · exact (hC.index_frame 91010 (by decide) (by decide) (Or.inl (by decide))).trans
      ((hB.metadata 91010 (by decide) (by decide) (by decide) (by decide)).trans hA.level)
  · exact hC.precision.trans
      ((hB.metadata 4500 (by decide) (by decide) (by decide) (by decide)).trans hA.precision)
  · exact hStep
  · rw [hStep]
    positivity
  · exact hMetadata
  · exact (hC.real_frame 90000 (by decide)).trans ((hB.real_frame 90000 (by decide)).trans hA.savedDelta)
  · exact hFront
  · change c.indices 91051+2*n ≤ c.indices 31
    rw [hC.nodes_pointer]
    have hbEnd : b.indices 91051+2*n ≤ b.indices 31 := by
      rw [hB.nodes,hB.frontier,hA0]
      omega
    exact hbEnd.trans hCFront
  · exact hMem
  · exact coefficient_data_pc hCData NLARootSeedTargetPoleProgram.size
  · change (matrixWords (c.indices 0) (c.indices 16) c.memory).charpoly=sourcePolynomial initial
    rw [hC0,hMetadata 16 (by decide) (by decide),hMatrix]
    rfl
  · rw [hFinalPoly,hPoly]
    exact hC.monic
  · rw [hFinalPoly,hPoly]
    have hDegreeB : (targetPolynomial b).natDegree=b.indices 0 := hC.degree
    exact hDegreeB.trans hB0
  · intro j hj
    rw [hFinalPoly,hPoly]
    change readComplex c.memory (c.indices 91050) j=(targetPolynomial b).coeff j
    exact hC.coefficients j (by change j ≤ b.indices 0; rw [hB0]; exact hj)
  · intro i
    change ‖readComplex c.memory (c.indices 91051) i‖ ≤ 3
    rw [hNode i]
    exact hBNorm i
  · intro i j hij
    change (readComplex c.memory (c.indices 91051) i).re < (readComplex c.memory (c.indices 91051) j).re
    rw [hNode i,hNode j]
    exact hBStrictN hij
  · intro i j hij
    change readComplex c.memory (c.indices 91051) i=readComplex c.memory (c.indices 91051) j at hij
    apply hBInj
    change readComplex b.memory (b.indices 91051) i=readComplex b.memory (b.indices 91051) j
    rw [←hNode i,←hNode j]
    exact hij
  · intro i j hne
    change (1/2:ℝ)^jitterExponent initial ≤
      ‖readComplex c.memory (c.indices 91051) i-readComplex c.memory (c.indices 91051) j‖
    rw [hNode i,hNode j]
    exact hBGap i j hne
  · rw [hFinalPoly,hPoly]
    change NLARootResidualCover.coefficientNorm (sourcePolynomial initial-targetPolynomial b) ≤
      (2:ℝ)^(a.indices 0)*(1/2:ℝ)^precisionBits initial+
        (a.indices 0:ℝ)^2*a.registers 190*(4:ℝ)^(a.indices 0) at hBError
    rw [hA0,hA.step] at hBError
    exact hBError

end NLARootSeedTargetPoleExecution
end
