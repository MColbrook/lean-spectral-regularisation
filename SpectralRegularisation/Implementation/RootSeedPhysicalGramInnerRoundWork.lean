module

public import SpectralRegularisation.Implementation.RootSeedPhysicalGramInnerDataWork

@[expose] public section

/-! One executed inner iteration in the fixed physical GS program.
Its projection trace is supplied by Projection47 itself; every control,
setup, transfer and advance instruction is included in the clock. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPhysicalGramInnerRound
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramProgram
  NLARootSeedPhysicalGramState NLARootSeedPhysicalGramParameters
  NLARootSeedPhysicalGramControl NLARootSeedPhysicalGramProjection
  NLARootSeedPhysicalGramInnerData

theorem inner_round (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n) (k : ℕ)
    (initial s : MachineState)
    (h : Invariant n source output reference residual frontier f c j k initial s)
    (hk : k < j.val) :
    ∃ ticks final,execute gramProgram ticks s = some final ∧ final.pc = address 6 ∧
      ticks ≤ 44*n+28 ∧
      Invariant n source output reference residual frontier f c j (k+1) initial final := by
  let entered : MachineState := {s with pc:=address 7}
  let ready := callResult 7 8 (projectionSetupState s)
  have hg : execute gramProgram 1 s = some entered := by
    simpa [entered,h.counter,h.column,hk] using inner_guard s h.pc
  have hSetup := projectionSetup_execution {entered with pc:=0} rfl
  have hs : execute gramProgram 5 entered = some ready :=
    execute_call 7 8 projectionSetup (by decide) rfl entered (projectionSetupState s) rfl 4
      hSetup.1 hSetup.2
  have hIn : NLAVectorProjectionDotData.Inputs n (output+2*n*k) reference residual
      {ready with pc:=0} := by
    have hi := setup_inputs _ _ _ _ _ _ k s h.toParameters h.uPointer
    exact {hi with}
  rcases source_separations _ _ _ _ _ _ k s h.toParameters (lt_trans hk j.is_lt) with
    ⟨hUF,hUV,hFV⟩
  rcases NLAVectorProjectionRoot.projectionProgram_correct n (output+2*n*k) reference residual
      {ready with pc:=0} rfl hIn hUF hUV hFV with
    ⟨ticks,projected,he,hh,hpc,hClock,hResult⟩
  have hp : NLAVectorProjectionRoot.Result n (output+2*n*k) reference residual
      (projectionSetupState s) projected :=
    projection_initial_pc _ _ _ _ (projectionSetupState s) projected 0 hResult
  have hc : execute gramProgram (ticks+1) ready = some (callResult 8 9 projected) :=
    execute_call 8 9 NLAVectorProjectionProgram.projectionProgram (by decide) rfl
      ready projected rfl ticks he hh
  let final := callResult 9 6 (innerAdvanceState projected)
  have hAdvance := innerAdvance_execution {callResult 8 9 projected with pc:=0} rfl
  have ha : execute gramProgram 3 (callResult 8 9 projected) = some final :=
    execute_call 9 6 innerAdvance (by decide) rfl (callResult 8 9 projected)
      (innerAdvanceState projected) rfl 2 hAdvance.1 hAdvance.2
  have hi := after_projection_invariant _ _ _ _ _ _ f c j k initial s projected h hk hp
  have hgs := NLAScalarTrialSelector.execute_trans gramProgram 1 5 s entered ready hg hs
  have hgc := NLAScalarTrialSelector.execute_trans gramProgram 6 (ticks+1) s ready
    (callResult 8 9 projected) hgs hc
  have hall := NLAScalarTrialSelector.execute_trans gramProgram (6+(ticks+1)) 3 s
    (callResult 8 9 projected) final hgc ha
  exact ⟨6+(ticks+1)+3,final,hall,rfl,by omega,hi⟩

end NLARootSeedPhysicalGramInnerRound
end
