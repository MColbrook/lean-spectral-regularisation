module

/- Attributed source port of BatchedCoreStoppedLinearClockWork; original pinned source SHA256 21f619195cbdb6b8f9b0e685068549aecdc0b0079864a1b5ef23f8df31004d6f. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedTileMassWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedCrossCallWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedLinearClock
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedData NLAFFTClientBatchedCoreStoppedTileMass
open NLAFFTClientBatchedCoreTwoProductWindowCall

theorem lower_prefix_linear (K q R : ℕ) (L : Layout) (g h shift vs ws : ℕ)
    (hg : 0<g) (hh : 0<h) (hm : g*(2*h)=L.halfPrecision) (hw : L.weightCount ≤ L.halfPrecision) :
    NLAFFTClientBatchedCoreFirstKernelPrefix.prefixClock K q R (lowerLayout L g h shift vs ws) ≤
      NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R (firstLayout (lowerLayout L g h shift vs ws))+
        400*(g*h)*(L.alpha+L.beta+1)+400 := by
  let T:=lowerLayout L g h shift vs ws
  let c:=chunks T
  have hc : c ≤ 2*g := lower_chunks L g h shift vs ws hh hm hw
  have h20 : 20*h+41 ≤ 61*h := by omega
  have h28 : 28*h+41 ≤ 69*h := by omega
  have he : NLAFFTClientBatchedCoreFirstKernelPrefix.prefixClock K q R T=
      NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R (firstLayout T)+
        c*L.alpha*(20*h+41)+(L.alpha*g)*(20*h+41)+(g*L.beta)*(28*h+41)+3*c+260 := by
    dsimp only [NLAFFTClientBatchedCoreFirstKernelPrefix.prefixClock,NLAFFTClientBatchedCoreFirstKernelWindowCall.windowClock,
      weightLayout,leftLayout,rightLayout,rightCount,twicePrecision,c,T,lowerLayout,currentLayout]
    simp only [ite_true]
    ring
  rw [he]
  calc
    _ ≤ NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R (firstLayout T)+
        (2*g)*L.alpha*(61*h)+(L.alpha*g)*(61*h)+(g*L.beta)*(69*h)+3*(2*g)+260 := by gcongr
    _ ≤ _ := by
      have hgh : g ≤ g*h := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left g (show 1 ≤ h by omega)
      nlinarith only [hgh,Nat.zero_le (g*h*L.alpha),Nat.zero_le (g*h*L.beta),Nat.zero_le (g*h)]

theorem lower_round_linear (K q R : ℕ) (L : Layout) (g h shift vs ws : ℕ)
    (hg : 0<g) (hh : 0<h) (hm : g*(2*h)=L.halfPrecision) (hw : L.weightCount ≤ L.halfPrecision) :
    NLAFFTClientBatchedCoreRhsBatchLoopData.roundBudget K q R (lowerLayout L g h shift vs ws) ≤
      NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R
        (NLAFFTClientBatchedCoreRhsBatchData.productLayout (lowerLayout L g h shift vs ws) g)+1000*g*g*h+400 := by
  let T:=lowerLayout L g h shift vs ws
  let c:=chunks T
  have hc : c ≤ 2*g := lower_chunks L g h shift vs ws hh hm hw
  have h40 : 40*h+41 ≤ 81*h := by omega
  have h66 : 66*h+15 ≤ 81*h := by omega
  have h12 : 12 ≤ 12*h := by omega
  have he : NLAFFTClientBatchedCoreRhsBatchLoopData.roundBudget K q R T=
      NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R (NLAFFTClientBatchedCoreRhsBatchData.productLayout T g)+
        g*g*(40*h+41)+c*(g*(66*h+15)+12)+138 := by
    dsimp only [NLAFFTClientBatchedCoreRhsBatchLoopData.roundBudget,windowClock,
      NLAFFTClientBatchedCoreRhsBatchData.gatherLayout,NLAFFTClientBatchedCoreRhsBatchData.joinLayout,
      NLABatchedPolynomialJoinExecution.joinClock,twicePrecision,triplePrecision,c,T,lowerLayout,currentLayout]
    ring
  rw [he]
  calc
    _ ≤ NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R (NLAFFTClientBatchedCoreRhsBatchData.productLayout T g)+
        g*g*(81*h)+(2*g)*(g*(81*h)+12*h)+138 := by gcongr
    _ ≤ _ := by
      have hgg:=Nat.mul_le_mul_left (g*h) (show 1 ≤ g by omega)
      nlinarith only [hgg,Nat.zero_le (g*g*h)]

theorem cross_linear (L : Layout) (g h : ℕ) (hh : 0<h) :
    NLAFFTClientBatchedCoreStoppedCrossCall.crossClock L g h ≤ 100*(g*h)*(L.alpha+L.beta+1)+100 := by
  have hb:=Nat.mul_le_mul_left (L.beta*g) (show 1 ≤ h by omega)
  dsimp only [NLAFFTClientBatchedCoreStoppedCrossCall.crossClock]
  nlinarith only [hb,Nat.zero_le (g*h*L.alpha),Nat.zero_le (g*h*L.beta),Nat.zero_le (g*h)]

theorem repack_linear (L : Layout) (hh : 0<L.halfPrecision) :
    NLAFFTClientBatchedCoreLeafRepackExecution.repackClock L ≤
      28*(L.channels*L.halfPrecision)*(L.alpha+L.beta)+115 := by
  have hb:=Nat.mul_le_mul_left (L.channels*(L.alpha+L.beta)) (show 1 ≤ L.halfPrecision by omega)
  dsimp only [NLAFFTClientBatchedCoreLeafRepackExecution.repackClock,
    NLAFFTClientBatchedCoreLeafRepackData.leftRows,NLAFFTClientBatchedCoreLeafRepackData.rightRows]
  nlinarith only [hb]

end NLAFFTClientBatchedCoreStoppedLinearClock
