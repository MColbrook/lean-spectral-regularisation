module

/- Attributed source port of BatchedCoreStoppedLeafClockWork; original pinned source SHA256 9e128eb6bc3b6dcd66cc3a36f13bf246fbddbf0553f14f842ef4af369f2eb701. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedLeafGridClockWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedLinearClockWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedLeafClock
open NLAThinProductBlocking NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedData
open NLAFFTClientBatchedCoreStoppedTileMass NLAFFTClientBatchedCoreStoppedGridClock NLAFFTClientBatchedCoreStoppedLeafGridClock

theorem capacity_linear (K q R : ℕ) (L : Layout) (g H shift vs ws : ℕ)
    (hg : 0<g) (hH : 0<H) (hm : g*H=L.halfPrecision)
    (hw : L.weightCount ≤ L.halfPrecision) (hStop : ¬2*g<L.alpha) :
    NLAFFTClientBatchedCoreTwoProductExecution.executionClock K q R (capacity L g H shift vs ws) ≤
      NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R (firstLayout (capacity L g H shift vs ws))+
        NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R (secondLayout (capacity L g H shift vs ws))+
          1000*g*g*H+400 := by
  let T:=capacity L g H shift vs ws
  let c:=chunks T
  have hc : c ≤ g := capacity_chunks L g H shift vs ws hH hm hw
  have ha : L.alpha ≤ 2*g := by omega
  have h20 : 20*H+41 ≤ 61*H := by omega
  have h44 : 44*H+15 ≤ 59*H := by omega
  have h12 : 12 ≤ 12*H := by omega
  have he : NLAFFTClientBatchedCoreTwoProductExecution.executionClock K q R T=
      NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R (firstLayout T)+
        NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R (secondLayout T)+
          c*L.alpha*(20*H+41)+(L.alpha*g)*(20*H+41)+(g*g)*(20*H+41)+
            c*(g*(44*H+15)+12)+3*c+316 := by
    dsimp only [NLAFFTClientBatchedCoreTwoProductExecution.executionClock,
      NLAFFTClientBatchedCoreTwoProductWindowCall.windowClock,
      NLABatchedPolynomialJoinExecution.joinClock,joinLayout,secondKeep,twicePrecision,
      weightLayout,leftLayout,rightLayout,rightCount,c,T,capacity,
      NLAFFTClientBatchedCorePackedLeafData.leafCapacity,NLAFFTClientBatchedCoreLeafBatchData.capacityLayout,
      NLAFFTClientBatchedCoreLeafRepackData.leafLayout,currentLayout]
    simp only [Nat.one_ne_zero,ite_false]
    ring
  rw [he]
  calc
    _ ≤ NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R (firstLayout T)+
        NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R (secondLayout T)+
          g*(2*g)*(61*H)+((2*g)*g)*(61*H)+(g*g)*(61*H)+
            g*(g*(59*H)+12*H)+3*g+316 := by gcongr
    _ ≤ _ := by
      have hg2:=Nat.mul_le_mul_left g (show 1 ≤ g by omega)
      have hH2:=Nat.mul_le_mul_left (g*g) (show 1 ≤ H by omega)
      have hgH:=Nat.mul_le_mul_right H (show 1 ≤ g by omega)
      nlinarith only [hg2,hH2,hgH,Nat.zero_le (g*g*H)]

theorem capacity_round (K q R : ℕ) (L : Layout) (g H shift vs ws : ℕ)
    (hg : 0<g) (hH : 0<H) (hm : g*H=L.halfPrecision)
    (hw : L.weightCount ≤ L.halfPrecision) (hStop : ¬2*g<L.alpha) :
    NLAFFTClientBatchedCoreLeafBatchLoopData.roundBudget K q R
      (NLAFFTClientBatchedCoreLeafRepackData.leafLayout (currentLayout L g H shift vs ws)) ≤
        13*squareBudget K q R g H := by
  have hl:=capacity_linear K q R L g H shift vs ws hg hH hm hw hStop
  have hf:=first_clock K q R L g H shift vs ws hg hStop
  have hs:=second_clock K q R L g H shift vs ws hg hH hm hw hStop
  have hExtra : 1000*g*g*H+435 ≤ squareBudget K q R g H := by
    dsimp only [squareBudget]
    nlinarith only [Nat.zero_le (NLAFFTClientPolynomialMatrixCoefficientExecution.coefficientClock K q R g H),
      Nat.zero_le (g*g*H),Nat.zero_le (g*g),Nat.zero_le g]
  change NLAFFTClientBatchedCoreTwoProductExecution.executionClock K q R (capacity L g H shift vs ws)+35 ≤ _
  omega

theorem finish_clock_bound (K q R : ℕ) (L : Layout) (g H shift vs ws : ℕ)
    (hg : 0<g) (hH : 0<H) (hm : g*H=L.halfPrecision)
    (hw : L.weightCount ≤ L.halfPrecision) (hStop : ¬2*g<L.alpha) :
    NLAFFTClientBatchedCorePackedLeafData.closedClock K q R (currentLayout L g H shift vs ws)+19 ≤
      13*blockCount L.beta g*squareBudget K q R g H+
        28*(g*H)*(L.alpha+L.beta)+157 := by
  have hr:=capacity_round K q R L g H shift vs ws hg hH hm hw hStop
  have hm':=Nat.mul_le_mul_left (blockCount L.beta g) hr
  have hp:=NLAFFTClientBatchedCoreStoppedLinearClock.repack_linear (currentLayout L g H shift vs ws) hH
  change NLAFFTClientBatchedCoreLeafRepackExecution.repackClock (currentLayout L g H shift vs ws) ≤
    28*(g*H)*(L.alpha+L.beta)+115 at hp
  change NLAFFTClientBatchedCoreLeafRepackExecution.repackClock (currentLayout L g H shift vs ws)+
    blockCount L.beta g*NLAFFTClientBatchedCoreLeafBatchLoopData.roundBudget K q R
      (NLAFFTClientBatchedCoreLeafRepackData.leafLayout (currentLayout L g H shift vs ws))+23+19 ≤ _
  nlinarith only [hm',hp]

end NLAFFTClientBatchedCoreStoppedLeafClock
