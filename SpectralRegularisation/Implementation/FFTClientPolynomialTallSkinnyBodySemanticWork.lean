module

/- Attributed source port of PolynomialTallSkinnyBodySemanticWork; original pinned source SHA256 75b45ebddf83da0dfe678fcfa19580e74f365138bd67810906eda86acd71f34a. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyBodyFramesWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyViewsWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialTallSkinnyBodySemantic
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialTallSkinnyProgram NLAFFTClientPolynomialTallSkinnyData NLAFFTClientPolynomialTallSkinnyBody
open NLAFFTClientPolynomialTallSkinnyBodyFrames NLAFFTClientPolynomialTallSkinnyViews NLAFFTClientPolynomialTallSkinnyAlgebra
variable {q R : ℕ}

def StepUpdated (L : Layout) (initial memory : ℕ → ℝ) (outer inner : ℕ) : Prop :=
  ∀ row < NLAPolynomialTileAccumulateData.copiedRows
      (NLAFFTClientPolynomialProductTileData.accumulateLayout (productLayout L outer)),
    ∀ col < L.cols, ∀ k < L.keep,
      NLAPolynomialTileAccumulateState.coefficient memory L.output L.cols L.keep
        (outer*L.order+row) col k=
      NLAPolynomialTileAccumulateState.coefficient initial L.output L.cols L.keep
        (outer*L.order+row) col k+(contribution L initial outer inner row col).coeff k

theorem body_execute_semantic (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (outer inner : ℕ) (s : MachineState)
    (hpc : s.pc=address K scheme 12) (hc : Counted L s) (hp : Pointers L outer inner s)
    (hCols : L.cols ≤ L.order) (hKeep : L.keep ≤ 2*L.inputCount+1)
    (hLeft : L.left+2*(L.rows*leftStride L+L.inner*L.inputCount+L.inputCount) ≤ L.arena)
    (hRight : L.right+2*(L.inner*rightStride L+L.cols*L.inputCount+L.inputCount) ≤ L.arena)
    (hBefore : L.output+2*(L.rows*(L.cols*L.keep)+L.cols*L.keep+L.keep) ≤ L.arena) :
    ∃ ticks t, execute (tallSkinnyProgram K scheme) ticks s=some t ∧ ticks ≤ bodyClock K q R L ∧
      (tallSkinnyProgram K scheme)[t.pc]?=some (.indexAdd 15102 15102 15011 (address K scheme 11)) ∧
      Counted L t ∧ t.indices 15102=inner ∧
      Pointers L outer (inner+1) (countedLoopBump t 15102 15011 (address K scheme 11)) ∧
      StepUpdated L s.memory t.memory outer inner ∧
      (∀ z, (z < NLAFFTClientPolynomialProductTilePhysicalFrame.writeStart (productLayout L outer) ∨
        NLAFFTClientPolynomialProductTilePhysicalFrame.writeEnd (productLayout L outer) ≤ z) →
        (z < L.arena ∨ NLAFFTClientPolynomialProductTileExecution.endAddress K q R (productLayout L outer) ≤ z) →
          t.memory z=s.memory z) ∧
      (∀ i, 15200 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ticks,t,left,right,he,ht,hBump,hCounted,hCounter,hPointers,hLW,hRW,
    hLeftPrefix,hRightPrefix,hPanelPrefix,hProduct,hFrame,hIndex,hReal⟩:=
    body_execute_frames K scheme hK hq L outer inner s hpc hc hp hCols hKeep hLeft hRight hBefore
  have hRightSpan : L.right+2*((L.inner*L.cols)*L.inputCount) ≤ L.arena := by
    dsimp only [rightStride] at hRight
    nlinarith only [hRight]
  refine ⟨ticks,t,he,ht,hBump,hCounted,hCounter,hPointers,?_,hFrame,hIndex,hReal⟩
  intro row hrow col hcol k hk
  have hBounds:=NLAPolynomialTileAccumulateState.retained_bounds
    (NLAFFTClientPolynomialProductTileData.accumulateLayout (productLayout L outer)) row col hrow hcol hCols
  have hRows:=NLAPolynomialTileAccumulateData.copiedRows_bounds
    (NLAFFTClientPolynomialProductTileData.accumulateLayout (productLayout L outer))
  have hr : row < L.order := by
    change row < (NLAFFTClientPolynomialProductTileData.accumulateLayout (productLayout L outer)).order
    omega
  have hco : col < L.order:=hBounds.2.1
  have hRow : outer*L.order+row < L.rows:=hBounds.1
  have hPanelProduct:=panels_product L outer inner s.memory left.memory right.memory
    hLW hRW hLeftPrefix hPanelPrefix hRightSpan row col hr hco hRow hcol
  let P : NLAFFTClientPolynomialProductTileData.Layout:={productLayout L outer with arena:=L.arena}
  have hOld:=NLAFFTClientPolynomialProductTileAlgebra.coefficient_prefix P s.memory right.memory
    hRightPrefix hBefore (outer*L.order+row) col k hRow hcol hk
  change NLAPolynomialTileAccumulateState.coefficient right.memory L.output L.cols L.keep
      (outer*L.order+row) col k=
    NLAPolynomialTileAccumulateState.coefficient s.memory L.output L.cols L.keep
      (outer*L.order+row) col k at hOld
  have hResult:=hProduct row hrow col hcol k hk
  change NLAPolynomialTileAccumulateState.coefficient t.memory L.output L.cols L.keep
      (outer*L.order+row) col k=
    NLAPolynomialTileAccumulateState.coefficient right.memory L.output L.cols L.keep
      (outer*L.order+row) col k+
      (NLAFFTClientPolynomialProductTileAlgebra.productPolynomial (productLayout L outer) right.memory row col).coeff k at hResult
  rw [hOld,hPanelProduct] at hResult
  exact hResult

end NLAFFTClientPolynomialTallSkinnyBodySemantic
