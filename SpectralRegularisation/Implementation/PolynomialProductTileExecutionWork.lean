module

public import SpectralRegularisation.Implementation.PolynomialProductTileProductWork
public import SpectralRegularisation.Implementation.PolynomialProductTileCropWork
public import SpectralRegularisation.Implementation.PolynomialProductTileAccumulateWork
public import SpectralRegularisation.Implementation.PolynomialProductTileAlgebraWork

@[expose] public section

noncomputable section
namespace NLAPolynomialProductTileExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialProductTileProgram NLAPolynomialProductTileData
open NLAPolynomialProductTileControl NLAPolynomialProductTileReady
open NLAPolynomialProductTileProduct NLAPolynomialProductTileCrop
open NLAPolynomialProductTileAccumulate NLAPolynomialProductTileAlgebra
variable {q R : ℕ}

def productTileClock (K q R : ℕ) (L : Layout) : ℕ :=
  NLAPolynomialMatrixCoefficientExecution.coefficientClock K q R L.order L.inputCount+
    cells L*(20*L.keep+41)+NLAPolynomialTileAccumulateRuntime.tileClock (accumulateLayout L)+112

def endAddress (K q R : ℕ) (L : Layout) : ℕ :=
  max (NLAPolynomialMatrixCoefficientData.endAddress K q R L.arena L.order L.inputCount) (temporaryEnd L)

/-- Ordinary operand panels are multiplied, interpolated, cropped and added
to the retained rows. No product tile, polynomial, future trace or clock is an input. -/
theorem productTileProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 2 ≤ K) (hq : 2 ≤ q) (L : Layout) (s : MachineState) (hpc : s.pc=0)
    (hi : Inputs L s) (hCols : L.cols ≤ L.order) (hKeep : L.keep ≤ samples L)
    (hLeft : L.left+2*(L.order*L.order)*L.inputCount ≤ L.arena)
    (hRight : L.right+2*(L.order*L.order)*L.inputCount ≤ L.arena)
    (hBefore : L.output+2*(L.rows*(L.cols*L.keep)+L.cols*L.keep+L.keep) ≤ L.arena) :
    ∃ ticks t, execute (productTileProgram K scheme) ticks s=some t ∧
      Halted (productTileProgram K scheme) t ∧ t.pc=address K scheme 8 ∧
      ticks ≤ productTileClock K q R L ∧ Updated L s.memory t.memory ∧
      t.indices 0=L.rows ∧ t.indices 1=L.cols ∧ t.indices 2=L.keep ∧
      t.indices 15=L.output ∧ t.indices 16=temporaryEnd L ∧
      (∀ z, (z < L.output ∨ L.output+2*(L.rows*(L.cols*L.keep)) ≤ z) →
        (z < L.arena ∨ endAddress K q R L ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 14100 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ready,hs,hpr,hcr,hsm,hsr,hsi⟩:=setup_execute K scheme L s hpc hi
  obtain ⟨tp,p,hp,hpp,htp,hcp,hProduct,hpm,hpi,hprr⟩:=
    product_execute K scheme hK hq L ready hpr hcr hLeft hRight
  obtain ⟨tc,c,hc,hpcrop,htc,hcc,hCrop,hcm,hci,hcrr⟩:=crop_execute K scheme L p hpp hcp
  obtain ⟨ta,a,ha,hpa,hta,hca,hUpdated,ham,hai,harr⟩:=
    accumulate_execute K scheme L c hpcrop hcc hCols hBefore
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
  have hReturn : t.indices 0=L.rows ∧ t.indices 1=L.cols ∧ t.indices 2=L.keep ∧
      t.indices 15=L.output ∧ t.indices 16=temporaryEnd L := by
    simpa only [hridx] using return_ready L a hca
  have hBase : L.arena ≤ cropBase L := by
    dsimp only [cropBase,coefficientBase]
    omega
  have hEnds : cropBase L ≤ cropEnd L ∧ cropEnd L ≤ temporaryEnd L := by
    simp only [cropEnd,temporaryEnd]
    omega
  have hPrefix (z : ℕ) (hz : z < L.arena) : c.memory z=s.memory z :=
    (hcm z (Or.inl (by omega))).trans ((hpm z (Or.inl hz)).trans (congrFun hsm z))
  have hProductOriginal : NLAPolynomialArrayInterpolationReconstruct.Coefficients p.memory
      (coefficientBase L) (cells L) (samples L)
      (NLAPolynomialMatrixCoefficientAlgebra.flatPolynomial (productPolynomial L s.memory) L.order) := by
    simpa only [hsm,productPolynomial] using hProduct
  refine ⟨31+tp+tc+ta+6,t,he,program_halted K scheme t hpt,hpt,?_,?_,
    hReturn.1,hReturn.2.1,hReturn.2.2.1,hReturn.2.2.2.1,hReturn.2.2.2.2,?_,?_,?_⟩
  · dsimp only [productTileClock]
    omega
  · intro row hrow col hcol k hk
    have hBounds:=NLAPolynomialTileAccumulateState.retained_bounds (accumulateLayout L) row col hrow hcol hCols
    have hRows:=NLAPolynomialTileAccumulateData.copiedRows_bounds (accumulateLayout L)
    have hrowOrder : row < L.order := by
      change row < (accumulateLayout L).order
      omega
    have hcolOrder : col < L.order := hBounds.2.1
    have hu:=hUpdated row hrow col hcol k hk
    change NLAPolynomialTileAccumulateState.coefficient a.memory L.output L.cols L.keep
      (L.rowStart+row) col k=
      NLAPolynomialTileAccumulateState.coefficient c.memory L.output L.cols L.keep
        (L.rowStart+row) col k+
      NLAPolynomialTileAccumulateState.coefficient c.memory (cropBase L) L.order L.keep row col k at hu
    change NLAPolynomialTileAccumulateState.coefficient t.memory L.output L.cols L.keep
      (L.rowStart+row) col k=_
    rw [hrm,hu,coefficient_prefix L s.memory c.memory hPrefix hBefore (L.rowStart+row) col k
      hBounds.1 hcol hk,crop_product_coefficient L s.memory p.memory c.memory
        hProductOriginal hCrop row col k hrowOrder hcolOrder hk hKeep]
  · intro z hz hzt
    have hProductFrame : z < L.arena ∨
        NLAPolynomialMatrixCoefficientData.endAddress K q R L.arena L.order L.inputCount ≤ z := by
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
  · intro i hi
    exact (hrhi i (by omega)).trans ((hai i hi).trans ((hci i hi).trans ((hpi i hi).trans (hsi i hi))))
  · intro i hi
    exact (congrFun hrr i).trans ((harr i hi).trans ((hcrr i hi).trans ((hprr i hi).trans (congrFun hsr i))))

end NLAPolynomialProductTileExecution
