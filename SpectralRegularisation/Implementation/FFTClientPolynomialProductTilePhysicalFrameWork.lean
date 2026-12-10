module

/- Attributed source port of PolynomialProductTilePhysicalFrameWork; original pinned source SHA256 5d10049bbc2e0458501ba1c1ed0ebcec0b636a5557adfb36cba8e3d9b814428f. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTileCallerWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTileAccumulatePhysicalWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTilePhysicalFrame
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialProductTileProgram NLAFFTClientPolynomialProductTileData
open NLAFFTClientPolynomialProductTileControl NLAFFTClientPolynomialProductTileReady
open NLAFFTClientPolynomialProductTileProduct NLAFFTClientPolynomialProductTileCrop
open NLAFFTClientPolynomialProductTileAccumulatePhysical
open NLAFFTClientPolynomialProductTileAlgebra NLAFFTClientPolynomialProductTileExecution
variable {q R : ℕ}

def writeStart (L : Layout) : ℕ :=
  NLAPolynomialTileAccumulateData.destinationStart (accumulateLayout L)

def writeEnd (L : Layout) : ℕ := writeStart L+
  NLAPolynomialTileAccumulateData.copiedRows (accumulateLayout L)*
    (2*NLAPolynomialTileAccumulateData.rowStride (accumulateLayout L))

theorem physical_frame (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (s : MachineState) (hpc : s.pc=0)
    (hi : Inputs L s) (hCols : L.cols ≤ L.order)
    (hLeft : L.left+2*(L.order*L.order)*L.inputCount ≤ L.arena)
    (hRight : L.right+2*(L.order*L.order)*L.inputCount ≤ L.arena)
    (hBefore : L.output+2*(L.rows*(L.cols*L.keep)+L.cols*L.keep+L.keep) ≤ L.arena)
    (ticks : ℕ) (final : MachineState)
    (heFinal : execute (productTileProgram K scheme) ticks s=some final)
    (hhFinal : Halted (productTileProgram K scheme) final) :
    ∀ z, (z < writeStart L ∨ writeEnd L ≤ z) →
      (z < L.arena ∨ endAddress K q R L ≤ z) → final.memory z=s.memory z := by
  obtain ⟨ready,hs,hpr,hcr,hsm,hsr,hsi⟩:=setup_execute K scheme L s hpc hi
  obtain ⟨tp,p,hp,hpp,htp,hcp,hProduct,hpm,hpi,hprr⟩:=
    product_execute K scheme hK hq L ready hpr hcr hLeft hRight
  obtain ⟨tc,c,hc,hpcrop,htc,hcc,hCrop,hcm,hci,hcrr⟩:=crop_execute K scheme L p hpp hcp
  obtain ⟨ta,a,ha,hpa,hta,hca,hUpdated,ham,hai,harr⟩:=
    accumulate_execute_physical K scheme L c hpcrop hcc hCols hBefore
  have hWrites : ∀ a∈returnAssignments, destination a < 14000 := by
    simp [returnAssignments,destination]
  obtain ⟨t,hr,hpt,hct,hrm,hrr,hridx,hrhi⟩:=assignments_execute K scheme L returnAssignments 7 8
    (by decide) rfl hWrites a hpa hca
  have hr6 : execute (productTileProgram K scheme) 6 a=some t := by
    simpa [returnAssignments] using hr
  have he : execute (productTileProgram K scheme) (31+tp+tc+ta+6) s=some t := by
    rw [execute_add,execute_add,execute_add,execute_add,
      hs,Option.bind_some,hp,Option.bind_some,hc,Option.bind_some,ha,Option.bind_some]
    exact hr6
  have hFinalEq:= (execute_halted_trace_unique (productTileProgram K scheme) s t final _ ticks
    he heFinal (program_halted K scheme t hpt) hhFinal).2
  rw [←hFinalEq]
  have hBase : L.arena ≤ cropBase L := by dsimp only [cropBase,coefficientBase];omega
  have hEnds : cropBase L ≤ cropEnd L ∧ cropEnd L ≤ temporaryEnd L := by
    simp only [cropEnd,temporaryEnd]
    omega
  intro z hz hzt
  have hProductFrame : z < L.arena ∨
      NLAFFTClientPolynomialMatrixCoefficientData.endAddress K q R L.arena L.order L.inputCount ≤ z := by
    rcases hzt with hzt|hzt
    · exact Or.inl hzt
    · exact Or.inr ((le_max_left _ _).trans hzt)
  have hCropFrame : z < cropBase L ∨ cropEnd L ≤ z := by
    rcases hzt with hzt|hzt
    · left;omega
    · right;exact hEnds.2.trans ((le_max_right _ _).trans hzt)
  have hAddFrame : z < cropEnd L ∨ temporaryEnd L ≤ z := by
    rcases hzt with hzt|hzt
    · left;omega
    · right;exact (le_max_right _ _).trans hzt
  exact (congrFun hrm z).trans ((ham z hz hAddFrame).trans
    ((hcm z hCropFrame).trans ((hpm z hProductFrame).trans (congrFun hsm z))))

theorem productTileProgram_correct_physical (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (s : MachineState) (hpc : s.pc=0)
    (hi : Inputs L s) (hCols : L.cols ≤ L.order) (hKeep : L.keep ≤ samples L)
    (hLeft : L.left+2*(L.order*L.order)*L.inputCount ≤ L.arena)
    (hRight : L.right+2*(L.order*L.order)*L.inputCount ≤ L.arena)
    (hBefore : L.output+2*(L.rows*(L.cols*L.keep)+L.cols*L.keep+L.keep) ≤ L.arena) :
    ∃ ticks t, execute (productTileProgram K scheme) ticks s=some t ∧
      Halted (productTileProgram K scheme) t ∧ t.pc=address K scheme 8 ∧
      ticks ≤ productTileClock K q R L ∧ Updated L s.memory t.memory ∧
      t.indices 0=L.rows ∧ t.indices 1=L.cols ∧ t.indices 2=L.keep ∧
      t.indices 15=L.output ∧ t.indices 16=temporaryEnd L ∧
      (∀ z, (z < writeStart L ∨ writeEnd L ≤ z) →
        (z < L.arena ∨ endAddress K q R L ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 14100 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ticks,t,he,hh,hpt,ht,hu,h0,h1,h2,h15,h16,hm,hidx,hr⟩:=
    productTileProgram_correct K scheme hK hq L s hpc hi hCols hKeep hLeft hRight hBefore
  exact ⟨ticks,t,he,hh,hpt,ht,hu,h0,h1,h2,h15,h16,
    physical_frame K scheme hK hq L s hpc hi hCols hLeft hRight hBefore ticks t he hh,hidx,hr⟩

end NLAFFTClientPolynomialProductTilePhysicalFrame
