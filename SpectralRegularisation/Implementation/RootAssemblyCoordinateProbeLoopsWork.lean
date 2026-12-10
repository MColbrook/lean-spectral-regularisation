module


public import SpectralRegularisation.Implementation.RootAssemblyCoordinateProbeWork

@[expose] public section

noncomputable section
set_option autoImplicit false

/- The proofs adapt the gather loop, inner round and initialized inner loop from
RootSeedPhysicalGramGatherLoopWork, RootSeedPhysicalGramInnerRoundWork and RootSeedPhysicalGramInnerLoopWork.
The new execution uses the source-read and subtraction kernels inside the standalone test program. -/

namespace NLARootSeedPhysicalGramGatherLoop
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramProgram
  NLARootSeedPhysicalGramState NLARootSeedPhysicalGramParameters
  NLARootSeedPhysicalGramControl NLARootSeedPhysicalGramGatherData
open NLARootAssemblyCoordinateProbe

theorem probe_loop_remaining (remaining k n source output reference residual frontier j : ℕ)
    (initial s : MachineState)
    (h : Invariant n source output reference residual frontier j k initial s)
    (hCount : k+remaining = n) (hj : j < n) :
    ∃ final,execute probeProgram (16*remaining+1) s = some final ∧
      final.pc = address 5 ∧ Result n source output reference residual frontier j initial final := by
  induction remaining generalizing k s with
  | zero =>
    have hk : k=n := by omega
    let final : MachineState := {s with pc:=address 5}
    refine ⟨final,?_,rfl,?_⟩
    · simpa [h.counter,h.count,hk] using probe_column_guard s h.pc
    · refine ⟨h.toParameters.pc_transfer _,?_,?_,?_,?_⟩
      · simpa only [hk] using h.words
      · exact h.memory
      · exact h.indices
      · exact h.reals
  | succ remaining ih =>
    have hk : k<n := by omega
    let entered : MachineState := {s with pc:=address 4}
    have hg : execute probeProgram 1 s = some entered := by
      simpa [entered,h.counter,h.count,hk] using probe_column_guard s h.pc
    have hr := columnRound_execution {entered with pc:=0} rfl h.one
    have hc := probe_call 4 3 columnRound (by decide) rfl entered
      (columnRoundState entered) rfl 14 hr.1 hr.2
    have hi := round_invariant _ _ _ _ _ _ _ _ initial s h hk hj
    rcases ih (k+1) (callResult 4 3 (columnRoundState entered)) hi (by omega) with
      ⟨final,he,hpc,hw⟩
    refine ⟨final,?_,hpc,hw⟩
    have hgc := NLAScalarTrialSelector.execute_trans probeProgram 1 15 s entered
      (callResult 4 3 (columnRoundState entered)) hg hc
    have hall := NLAScalarTrialSelector.execute_trans probeProgram 16 (16*remaining+1) s
      (callResult 4 3 (columnRoundState entered)) final hgc he
    have ht : 16+(16*remaining+1) = 16*(remaining+1)+1 := by omega
    rw [ht] at hall
    exact hall

theorem probe_gather_correct (n source output reference residual frontier j : ℕ)
    (initial : MachineState) (hp : initial.pc = address 2)
    (h : Parameters n source output reference residual frontier initial)
    (hJ : initial.indices 92010 = j) (hj : j < n) :
    ∃ final,execute probeProgram (16*n+7) initial = some final ∧
      final.pc = address 5 ∧ Result n source output reference residual frontier j initial final := by
  have hs := columnSetup_execution {initial with pc:=0} rfl
  have hc := probe_call 2 3 columnSetup (by decide) rfl initial
    (columnSetupState initial) hp 5 hs.1 hs.2
  have hi := setup_invariant _ _ _ _ _ _ _ initial h hJ
  rcases probe_loop_remaining n 0 n source output reference residual frontier j initial
    (callResult 2 3 (columnSetupState initial)) hi (by omega) hj with ⟨final,he,hpc,hw⟩
  refine ⟨final,?_,hpc,hw⟩
  have hall := NLAScalarTrialSelector.execute_trans probeProgram 6 (16*n+1) initial
    (callResult 2 3 (columnSetupState initial)) final hc he
  have ht : 6+(16*n+1) = 16*n+7 := by omega
  rw [ht] at hall
  exact hall

end NLARootSeedPhysicalGramGatherLoop

namespace NLARootSeedPhysicalGramInnerRound
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramProgram
  NLARootSeedPhysicalGramState NLARootSeedPhysicalGramParameters
  NLARootSeedPhysicalGramControl NLARootSeedPhysicalGramProjection
  NLARootSeedPhysicalGramInnerData
open NLARootAssemblyCoordinateProbe

theorem probe_inner_round (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n) (k : ℕ)
    (initial s : MachineState)
    (h : Invariant n source output reference residual frontier f c j k initial s)
    (hk : k < j.val) :
    ∃ ticks final,execute probeProgram ticks s = some final ∧ final.pc = address 6 ∧
      ticks ≤ 44*n+28 ∧
      Invariant n source output reference residual frontier f c j (k+1) initial final := by
  let entered : MachineState := {s with pc:=address 7}
  let ready := callResult 7 8 (projectionSetupState s)
  have hg : execute probeProgram 1 s = some entered := by
    simpa [entered,h.counter,h.column,hk] using probe_inner_guard s h.pc
  have hSetup := projectionSetup_execution {entered with pc:=0} rfl
  have hs : execute probeProgram 5 entered = some ready :=
    probe_call 7 8 projectionSetup (by decide) rfl entered (projectionSetupState s) rfl 4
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
  have hc : execute probeProgram (ticks+1) ready = some (callResult 8 9 projected) :=
    probe_call 8 9 NLAVectorProjectionProgram.projectionProgram (by decide) rfl
      ready projected rfl ticks he hh
  let final := callResult 9 6 (innerAdvanceState projected)
  have hAdvance := innerAdvance_execution {callResult 8 9 projected with pc:=0} rfl
  have ha : execute probeProgram 3 (callResult 8 9 projected) = some final :=
    probe_call 9 6 innerAdvance (by decide) rfl (callResult 8 9 projected)
      (innerAdvanceState projected) rfl 2 hAdvance.1 hAdvance.2
  have hi := after_projection_invariant _ _ _ _ _ _ f c j k initial s projected h hk hp
  have hgs := NLAScalarTrialSelector.execute_trans probeProgram 1 5 s entered ready hg hs
  have hgc := NLAScalarTrialSelector.execute_trans probeProgram 6 (ticks+1) s ready
    (callResult 8 9 projected) hgs hc
  have hall := NLAScalarTrialSelector.execute_trans probeProgram (6+(ticks+1)) 3 s
    (callResult 8 9 projected) final hgc ha
  exact ⟨6+(ticks+1)+3,final,hall,rfl,by omega,hi⟩

end NLARootSeedPhysicalGramInnerRound

namespace NLARootSeedPhysicalGramInnerLoop
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramProgram
  NLARootSeedPhysicalGramState NLARootSeedPhysicalGramParameters
  NLARootSeedPhysicalGramControl NLARootSeedPhysicalGramInnerData
  NLARootSeedPhysicalGramInnerRound NLARootSeedPhysicalGramVector
  NLAVectorProjectionEuclidean NLARootSeedGramSchmidt NLARootSeedPhysicalGramMath
open NLARootAssemblyCoordinateProbe

theorem probe_loop_remaining (remaining k n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n)
    (initial s : MachineState)
    (h : Invariant n source output reference residual frontier f c j k initial s)
    (hCount : k+remaining = j.val) :
    ∃ ticks final,execute probeProgram ticks s = some final ∧ final.pc = address 10 ∧
      ticks ≤ (44*n+28)*remaining+1 ∧
      Result n source output reference residual frontier f c j initial final := by
  induction remaining generalizing k s with
  | zero =>
    have hk : k=j.val := by omega
    let final : MachineState := {s with pc:=address 10}
    refine ⟨1,final,?_,rfl,by omega,?_⟩
    · simpa [final,h.counter,h.column,hk] using probe_inner_guard s h.pc
    · refine ⟨h.toParameters.pc_transfer _,h.column,h.reference_vector,?_,h.columns,h.memory,h.indices,h.reals⟩
      simpa only [hk] using h.residual_vector
  | succ remaining ih =>
    have hk : k < j.val := by omega
    rcases probe_inner_round _ _ _ _ _ _ f c j k initial s h hk with ⟨t1,mid,he1,hpc1,hClock1,hi⟩
    rcases ih (k+1) mid hi (by omega) with ⟨t2,final,he2,hpc2,hClock2,hw⟩
    have he := NLAScalarTrialSelector.execute_trans probeProgram t1 t2 s mid final he1 he2
    refine ⟨t1+t2,final,he,hpc2,?_,hw⟩
    rw [Nat.mul_succ]
    omega

theorem probe_initialized_inner_loop (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n)
    (initial : MachineState) (hp : initial.pc = address 5)
    (h : Parameters n source output reference residual frontier initial)
    (hJ : initial.indices 92010 = j.val)
    (hr : vector n 1 reference initial.memory = f j)
    (hv : vector n 1 residual initial.memory = f j)
    (hu : ∀ i : Fin n,i.val < j.val → outputColumn n output initial.memory i = scaledGram f c i) :
    ∃ ticks final,execute probeProgram ticks initial = some final ∧ final.pc = address 10 ∧
      ticks ≤ (44*n+28)*j.val+4 ∧
      Result n source output reference residual frontier f c j initial final := by
  have hs := innerSetup_execution {initial with pc:=0} rfl
  have hc := probe_call 5 6 innerSetup (by decide) rfl initial
    (innerSetupState initial) hp 2 hs.1 hs.2
  have hi := setup_invariant _ _ _ _ _ _ f c j initial h hJ hr hv hu
  rcases probe_loop_remaining j.val 0 n source output reference residual frontier f c j initial
    (callResult 5 6 (innerSetupState initial)) hi (by omega) with ⟨ticks,final,he,hpc,hClock,hw⟩
  have hall := NLAScalarTrialSelector.execute_trans probeProgram 3 ticks initial
    (callResult 5 6 (innerSetupState initial)) final hc he
  exact ⟨3+ticks,final,hall,hpc,by omega,hw⟩


end NLARootSeedPhysicalGramInnerLoop

end
