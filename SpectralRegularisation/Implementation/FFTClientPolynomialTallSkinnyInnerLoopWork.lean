module

/- Attributed source port of PolynomialTallSkinnyInnerLoopWork; original pinned source SHA256 0d60b865573cd4d1ea9d2ffc4ca1a5a2ba8e3f39e9e6970c70042ea5fdae85d9. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyBodyWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialTallSkinnyInnerLoop
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialTallSkinnyProgram NLAFFTClientPolynomialTallSkinnyData
open NLAFFTClientPolynomialTallSkinnyBody NLAFFTClientPolynomialTallSkinnyState
variable {q R : ℕ}

def arenaEnd (K q R : ℕ) (L : Layout) : ℕ :=
  NLAFFTClientPolynomialProductTileExecution.endAddress K q R (productLayout L 0)

theorem arenaEnd_agrees (K q R : ℕ) (L : Layout) (outer : ℕ) :
    arenaEnd K q R L=NLAFFTClientPolynomialProductTileExecution.endAddress K q R (productLayout L outer) := rfl

structure Invariant (K q R : ℕ) (L : Layout) (initial : MachineState) (outer inner : ℕ)
    (s : MachineState) : Prop where
  counted : Counted L s
  pointers : Pointers L outer inner s
  memoryFrame : ∀ z, (z < L.output ∨ outputEnd L ≤ z) →
    (z < L.arena ∨ arenaEnd K q R L ≤ z) → s.memory z=initial.memory z
  indexFrame : ∀ i, 15200 ≤ i → s.indices i=initial.indices i
  realFrame : ∀ i, 32 ≤ i → s.registers i=initial.registers i

theorem invariant_pc (K q R : ℕ) (L : Layout) (initial s : MachineState)
    (outer inner pc : ℕ) (h : Invariant K q R L initial outer inner s) :
    Invariant K q R L initial outer inner {s with pc:=pc} := by
  exact ⟨counted_transfer L s _ h.counted (fun _ _ => rfl),
    pointers_transfer L outer inner s _ h.pointers (fun _ _ => rfl),h.memoryFrame,h.indexFrame,h.realFrame⟩

theorem write_frame_from_global (L : Layout) (outer z : ℕ)
    (hz : z < L.output ∨ outputEnd L ≤ z) :
    z < NLAFFTClientPolynomialProductTilePhysicalFrame.writeStart (productLayout L outer) ∨
      NLAFFTClientPolynomialProductTilePhysicalFrame.writeEnd (productLayout L outer) ≤ z := by
  apply NLAPolynomialTileAccumulateState.writeback_frame_from_global
    (NLAFFTClientPolynomialProductTileData.accumulateLayout (productLayout L outer)) z
  simpa [productLayout,NLAFFTClientPolynomialProductTileData.accumulateLayout,
    NLAPolynomialTileAccumulateData.rowStride,outputEnd,outputWords,outputCount,outputStride] using hz

/-- This loop theorem establishes actual finite execution, charged time and
frames. Polynomial-matrix correctness is proved separately from the derived
panel words; no matrix-product assertion is inferred from this protocol invariant. -/
theorem inner_loop_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (outer : ℕ) (initial s : MachineState)
    (hpc : s.pc=address K scheme 11) (hInv : Invariant K q R L initial outer 0 s)
    (hCols : L.cols ≤ L.order) (hKeep : L.keep ≤ 2*L.inputCount+1)
    (hLeft : L.left+2*(L.rows*leftStride L+L.inner*L.inputCount+L.inputCount) ≤ L.arena)
    (hRight : L.right+2*(L.inner*rightStride L+L.cols*L.inputCount+L.inputCount) ≤ L.arena)
    (hBefore : L.output+2*(L.rows*(L.cols*L.keep)+L.cols*L.keep+L.keep) ≤ L.arena) :
    ∃ ticks t, execute (tallSkinnyProgram K scheme) ticks s=some t ∧
      t.pc=address K scheme 20 ∧
      ticks ≤ NLAThinProductBlocking.blockCount L.inner L.order*(bodyClock K q R L+2)+1 ∧
      Invariant K q R L initial outer (NLAThinProductBlocking.blockCount L.inner L.order) t := by
  let Inv:=Invariant K q R L initial outer
  have hBody : ∀ (inner : ℕ) (u : MachineState),
      inner < NLAThinProductBlocking.blockCount L.inner L.order → u.pc=address K scheme 11 →
      u.indices 15102=inner → u.indices 15027=NLAThinProductBlocking.blockCount L.inner L.order →
      u.indices 15011=1 → Inv inner u →
      ∃ (ticks : ℕ) (v : MachineState),
        execute (tallSkinnyProgram K scheme) ticks {u with pc:=address K scheme 12}=some v ∧
        ticks ≤ bodyClock K q R L ∧
        (tallSkinnyProgram K scheme)[v.pc]?=some (.indexAdd 15102 15102 15011 (address K scheme 11)) ∧
        v.indices 15102=inner ∧ v.indices 15027=NLAThinProductBlocking.blockCount L.inner L.order ∧
        v.indices 15011=1 ∧ Inv (inner+1) (countedLoopBump v 15102 15011 (address K scheme 11)) := by
    intro inner u _ _ _ _ _ hu
    have hUI:=invariant_pc K q R L initial u outer inner (address K scheme 12) hu
    obtain ⟨tb,v,left,right,heb,htb,hBump,hCounted,hCounter,hPointers,hLW,hRW,hProduct,hMem,hIdx,hReal⟩:=
      body_execute K scheme hK hq L outer inner {u with pc:=address K scheme 12}
        rfl hUI.counted hUI.pointers hCols hKeep hLeft hRight hBefore
    refine ⟨tb,v,heb,htb,hBump,hCounter,hCounted.inner,hCounted.params.one_eq,?_⟩
    refine ⟨?_,hPointers,?_,?_,?_⟩
    · exact counted_bump L v hCounted 15102 15011 (address K scheme 11) (by omega)
    · intro z hz hzt
      have hLocal : v.memory z=u.memory z:=hMem z (write_frame_from_global L outer z hz)
        (by simpa only [←arenaEnd_agrees K q R L outer] using hzt)
      exact hLocal.trans (hu.memoryFrame z hz hzt)
    · intro i hi
      have hn : i ≠ 15102 := by omega
      simpa [countedLoopBump,hn] using (hIdx i hi).trans (hu.indexFrame i hi)
    · intro i hi
      exact (hReal i hi).trans (hu.realFrame i hi)
  obtain ⟨ticks,t,he,hpt,hCounter,hCount,hOne,hFinal,ht⟩:=
    countedLoop_execution_at (tallSkinnyProgram K scheme) 15102 15027 15011
      (address K scheme 11) (address K scheme 12) (address K scheme 20)
      (NLAThinProductBlocking.blockCount L.inner L.order) (bodyClock K q R L)
      (by decide) (by decide) (inner_guard_instruction K scheme) Inv hBody
      (NLAThinProductBlocking.blockCount L.inner L.order) 0 s (by omega)
      hpc hInv.pointers.inner_eq hInv.counted.inner hInv.counted.params.one_eq hInv
  have hI : Invariant K q R L initial outer (NLAThinProductBlocking.blockCount L.inner L.order) t := by
    exact ⟨counted_transfer L {t with pc:=address K scheme 11} t hFinal.counted (fun _ _ => rfl),
      pointers_transfer L outer _ {t with pc:=address K scheme 11} t hFinal.pointers (fun _ _ => rfl),
      hFinal.memoryFrame,hFinal.indexFrame,hFinal.realFrame⟩
  exact ⟨ticks,t,he,hpt,by simpa only [Nat.add_assoc] using ht,hI⟩

end NLAFFTClientPolynomialTallSkinnyInnerLoop
