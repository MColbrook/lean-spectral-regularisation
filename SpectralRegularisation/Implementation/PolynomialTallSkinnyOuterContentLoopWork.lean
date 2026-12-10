module

public import SpectralRegularisation.Implementation.PolynomialTallSkinnyOuterSemanticWork

@[expose] public section

noncomputable section
namespace NLAPolynomialTallSkinnyOuterContentLoop
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialTallSkinnyProgram NLAPolynomialTallSkinnyData NLAPolynomialTallSkinnyBody
open NLAPolynomialTallSkinnyState NLAPolynomialTallSkinnyOuterSemantic
variable {q R : ℕ}

theorem outer_loop_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 2 ≤ K) (hq : 2 ≤ q) (L : Layout) (initial s : MachineState)
    (hpc : s.pc=address K scheme 9) (hInv : Invariant K q R L initial 0 s) (hw : 0 < L.order)
    (hCols : L.cols ≤ L.order) (hKeep : L.keep ≤ 2*L.inputCount+1)
    (hLeft : L.left+2*(L.rows*leftStride L+L.inner*L.inputCount+L.inputCount) ≤ L.arena)
    (hRight : L.right+2*(L.inner*rightStride L+L.cols*L.inputCount+L.inputCount) ≤ L.arena)
    (hBefore : L.output+2*(L.rows*(L.cols*L.keep)+L.cols*L.keep+L.keep) ≤ L.arena)
    (hLeftInput : L.left+2*((L.rows*L.inner)*L.inputCount) ≤ L.output)
    (hRightInput : L.right+2*((L.inner*L.cols)*L.inputCount) ≤ L.output) :
    ∃ ticks t, execute (tallSkinnyProgram K scheme) ticks s=some t ∧
      t.pc=address K scheme 22 ∧
      ticks ≤ NLAThinProductBlocking.blockCount L.rows L.order*
        (NLAThinProductBlocking.blockCount L.inner L.order*(bodyClock K q R L+2)+8)+1 ∧
      Invariant K q R L initial (NLAThinProductBlocking.blockCount L.rows L.order) t := by
  let Inv:=Invariant K q R L initial
  have hBody : ∀ (outer : ℕ) (u : MachineState),
      outer < NLAThinProductBlocking.blockCount L.rows L.order → u.pc=address K scheme 9 →
      u.indices 15100=outer → u.indices 15026=NLAThinProductBlocking.blockCount L.rows L.order →
      u.indices 15011=1 → Inv outer u →
      ∃ (ticks : ℕ) (v : MachineState),
        execute (tallSkinnyProgram K scheme) ticks {u with pc:=address K scheme 10}=some v ∧
        ticks ≤ NLAThinProductBlocking.blockCount L.inner L.order*(bodyClock K q R L+2)+6 ∧
        (tallSkinnyProgram K scheme)[v.pc]?=some (.indexAdd 15100 15100 15011 (address K scheme 9)) ∧
        v.indices 15100=outer ∧ v.indices 15026=NLAThinProductBlocking.blockCount L.rows L.order ∧
        v.indices 15011=1 ∧ Inv (outer+1) (countedLoopBump v 15100 15011 (address K scheme 9)) := by
    intro outer u _ _ _ _ _ hu
    exact body_execute K scheme hK hq L outer initial {u with pc:=address K scheme 10}
      rfl (invariant_pc K q R L initial u outer (address K scheme 10) hu) hw hCols hKeep hLeft hRight hBefore hLeftInput hRightInput
  obtain ⟨ticks,t,he,hpt,hCounter,hCount,hOne,hFinal,ht⟩:=
    countedLoop_execution_at (tallSkinnyProgram K scheme) 15100 15026 15011
      (address K scheme 9) (address K scheme 10) (address K scheme 22)
      (NLAThinProductBlocking.blockCount L.rows L.order)
      (NLAThinProductBlocking.blockCount L.inner L.order*(bodyClock K q R L+2)+6)
      (by decide) (by decide) (outer_guard_instruction K scheme) Inv hBody
      (NLAThinProductBlocking.blockCount L.rows L.order) 0 s (by omega)
      hpc hInv.outer_eq hInv.counted.rows hInv.counted.params.one_eq hInv
  have hI : Invariant K q R L initial (NLAThinProductBlocking.blockCount L.rows L.order) t := by
    exact ⟨⟨counted_transfer L {t with pc:=address K scheme 9} t hFinal.counted (fun _ _ => rfl),
      hFinal.outer_eq,hFinal.rowStart_eq,hFinal.memoryFrame,hFinal.indexFrame,hFinal.realFrame⟩,hFinal.content⟩
  exact ⟨ticks,t,he,hpt,by simpa only [Nat.add_assoc] using ht,hI⟩


end NLAPolynomialTallSkinnyOuterContentLoop
