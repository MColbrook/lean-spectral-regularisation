module

/- Attributed source port of PolynomialTallSkinnyCoverWork; original pinned source SHA256 042a5209248d97345469d8ee03ee848343a2c0d8affa4a079831794c25ac63d5. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyControlWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyReadyWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialTallSkinnyCover
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialTallSkinnyProgram NLAFFTClientPolynomialTallSkinnyData
open NLAFFTClientPolynomialTallSkinnyControl NLAFFTClientPolynomialTallSkinnyReady
variable {q R : ℕ}

theorem cover_execute (rows : Bool) (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (s : MachineState) (hw : 0 < L.order)
    (hpc : s.pc=address K scheme (if rows then 3 else 6)) (hc : Params L s) :
    ∃ t, execute (tallSkinnyProgram K scheme)
        (3*NLAThinProductBlocking.blockCount (if rows then L.rows else L.inner) L.order+8) s=some t ∧
      t.pc=address K scheme (if rows then 5 else 8) ∧ Params L t ∧
      t.indices 1611=NLAThinProductBlocking.blockCount (if rows then L.rows else L.inner) L.order ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 15000 ≤ i → t.indices i=s.indices i) := by
  let args:=if rows then rowCoverAssignments else innerCoverAssignments
  let b:=if rows then 3 else 6
  let cb:=if rows then 4 else 7
  let next:=if rows then 5 else 8
  let n:=if rows then L.rows else L.inner
  have hBlock : block K scheme b=call K scheme b cb (program args) := by cases rows <;> rfl
  have hKeeps : ∀ a∈args, ¬paramSlot (destination a) := by
    cases rows <;> simp [args,rowCoverAssignments,innerCoverAssignments,destination,paramSlot]
  have hWrites : ∀ a∈args, destination a < 15200 := by
    cases rows <;> simp [args,rowCoverAssignments,innerCoverAssignments,destination]
  obtain ⟨ready,hs,hpr,hcr,hsm,hsr,hidx,hHigh⟩:=settings_execute K scheme L args b cb
    (by cases rows <;> decide) hBlock hKeeps hWrites s hpc hc
  have hReady : ready.indices 1600=n ∧ ready.indices 1601=L.order := by
    cases rows
    · simpa [hidx,args,n] using inner_cover_ready L s hc
    · simpa [hidx,args,n] using row_cover_ready L s hc
  obtain ⟨u,hec,hhc,hpu,hMultiple,hCount,hCover,hWidth,hLeast,hm,hr,hidxc⟩:=
    NLANaturalTileCover.coverProgram_correct n L.order hw {ready with pc:=0} rfl hReady.1 hReady.2
  have hKernelBlock : block K scheme cb=call K scheme cb next NLANaturalTileCover.coverProgram := by
    cases rows <;> rfl
  have hCall:=execute_call K scheme cb next NLANaturalTileCover.coverProgram
    (by cases rows <;> decide) hKernelBlock ready u hpr (3*NLAThinProductBlocking.blockCount n L.order+4) hec hhc
  have hExec : execute (tallSkinnyProgram K scheme)
      (args.length+1+(3*NLAThinProductBlocking.blockCount n L.order+4+1)) s=
        some (callResult K scheme cb next u) := by
    rw [execute_add,hs,Option.bind_some]
    exact hCall
  have hLen : args.length=2 := by cases rows <;> rfl
  have hArgsHigh (i : ℕ) (hi : 15000 ≤ i) : ready.indices i=s.indices i := by
    rw [hidx]
    apply run_index_outside
    intro a ha
    have hLow : ∀ a∈args, destination a < 15000 := by
      cases rows <;> simp [args,rowCoverAssignments,innerCoverAssignments,destination]
    have h:=hLow a ha
    omega
  refine ⟨callResult K scheme cb next u,?_,rfl,?_,hCount,hm.trans hsm,hr.trans hsr,?_⟩
  · change execute (tallSkinnyProgram K scheme)
      (3*NLAThinProductBlocking.blockCount n L.order+8) s=some (callResult K scheme cb next u)
    have hTime : args.length+1+(3*NLAThinProductBlocking.blockCount n L.order+4+1)=
        3*NLAThinProductBlocking.blockCount n L.order+8 := by omega
    simpa only [hTime] using hExec
  · apply params_transfer L ready _ hcr
    intro i hslot
    exact hidxc i (by dsimp only [paramSlot] at hslot;omega)
      (by dsimp only [paramSlot] at hslot;omega) (by dsimp only [paramSlot] at hslot;omega)
  · intro i hi
    exact (hidxc i (by omega) (by omega) (by omega)).trans (hArgsHigh i hi)

end NLAFFTClientPolynomialTallSkinnyCover
