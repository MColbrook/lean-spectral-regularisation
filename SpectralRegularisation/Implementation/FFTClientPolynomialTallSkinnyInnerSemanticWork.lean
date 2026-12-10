module

/- Attributed source port of PolynomialTallSkinnyInnerSemanticWork; original pinned source SHA256 64e09c496e4ca589cfac95aeab0ec49d383727a4ba3df5baf31b6d18d46ce8e6. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyInnerLoopWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyContentStepWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialTallSkinnyInnerSemantic
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialTallSkinnyProgram NLAFFTClientPolynomialTallSkinnyData
open NLAFFTClientPolynomialTallSkinnyBody NLAFFTClientPolynomialTallSkinnyState
open NLAFFTClientPolynomialTallSkinnyContent NLAFFTClientPolynomialTallSkinnyInputReference
variable {q R : ℕ}

structure Invariant (K q R : ℕ) (L : Layout) (initial : MachineState) (outer inner : ℕ)
    (s : MachineState) : Prop extends
    NLAFFTClientPolynomialTallSkinnyInnerLoop.Invariant K q R L initial outer inner s where
  content : Content L initial.memory s.memory outer inner

theorem invariant_pc (K q R : ℕ) (L : Layout) (initial s : MachineState)
    (outer inner pc : ℕ) (h : Invariant K q R L initial outer inner s) :
    Invariant K q R L initial outer inner {s with pc:=pc} := by
  exact ⟨NLAFFTClientPolynomialTallSkinnyInnerLoop.invariant_pc K q R L initial s outer inner pc h.toInvariant,h.content⟩

theorem inner_loop_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (outer : ℕ) (initial s : MachineState)
    (hpc : s.pc=address K scheme 11) (hInv : Invariant K q R L initial outer 0 s)
    (hCols : L.cols ≤ L.order) (hKeep : L.keep ≤ 2*L.inputCount+1)
    (hLeft : L.left+2*(L.rows*leftStride L+L.inner*L.inputCount+L.inputCount) ≤ L.arena)
    (hRight : L.right+2*(L.inner*rightStride L+L.cols*L.inputCount+L.inputCount) ≤ L.arena)
    (hBefore : L.output+2*(L.rows*(L.cols*L.keep)+L.cols*L.keep+L.keep) ≤ L.arena)
    (hLeftInput : L.left+2*((L.rows*L.inner)*L.inputCount) ≤ L.output)
    (hRightInput : L.right+2*((L.inner*L.cols)*L.inputCount) ≤ L.output) :
    ∃ ticks t, execute (tallSkinnyProgram K scheme) ticks s=some t ∧
      t.pc=address K scheme 20 ∧
      ticks ≤ NLAThinProductBlocking.blockCount L.inner L.order*(bodyClock K q R L+2)+1 ∧
      Invariant K q R L initial outer (NLAThinProductBlocking.blockCount L.inner L.order) t := by
  let Inv:=Invariant K q R L initial outer
  have hOutEnd : outputEnd L ≤ L.arena := by
    dsimp only [outputEnd,outputWords,outputCount,outputStride]
    nlinarith only [hBefore]
  have hOutBase : L.output ≤ L.arena := by
    dsimp only [outputEnd] at hOutEnd
    omega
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
    obtain ⟨tb,v,heb,htb,hBump,hCounted,hCounter,hPointers,hStep,hMem,hIdx,hReal⟩:=
      NLAFFTClientPolynomialTallSkinnyBodySemantic.body_execute_semantic K scheme hK hq L outer inner
        {u with pc:=address K scheme 12} rfl hUI.counted hUI.pointers
        hCols hKeep hLeft hRight hBefore
    have hInputs : InputsEqual L initial.memory u.memory :=
      inputs_prefix L initial.memory u.memory
        (fun z hz => hu.memoryFrame z (Or.inl hz) (Or.inl (by omega))) hLeftInput hRightInput
    have hContentNext:=NLAFFTClientPolynomialTallSkinnyContentStep.content_step L initial.memory u.memory
      v.memory outer inner hu.content hInputs hStep hOutEnd
      (fun z hz hzt => hMem z hz (Or.inl hzt))
    refine ⟨tb,v,heb,htb,hBump,hCounter,hCounted.inner,hCounted.params.one_eq,?_,hContentNext⟩
    refine ⟨?_,hPointers,?_,?_,?_⟩
    · exact counted_bump L v hCounted 15102 15011 (address K scheme 11) (by omega)
    · intro z hz hzt
      have hLocal : v.memory z=u.memory z:=hMem z
        (NLAFFTClientPolynomialTallSkinnyInnerLoop.write_frame_from_global L outer z hz)
        (by simpa only [←NLAFFTClientPolynomialTallSkinnyInnerLoop.arenaEnd_agrees K q R L outer] using hzt)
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
  have hProtocol : NLAFFTClientPolynomialTallSkinnyInnerLoop.Invariant K q R L initial outer
      (NLAThinProductBlocking.blockCount L.inner L.order) t := by
    exact ⟨counted_transfer L {t with pc:=address K scheme 11} t hFinal.counted (fun _ _ => rfl),
      pointers_transfer L outer _ {t with pc:=address K scheme 11} t hFinal.pointers (fun _ _ => rfl),
      hFinal.memoryFrame,hFinal.indexFrame,hFinal.realFrame⟩
  exact ⟨ticks,t,he,hpt,by simpa only [Nat.add_assoc] using ht,hProtocol,hFinal.content⟩

end NLAFFTClientPolynomialTallSkinnyInnerSemantic

