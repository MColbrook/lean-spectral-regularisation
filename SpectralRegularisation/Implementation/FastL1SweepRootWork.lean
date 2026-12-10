module

public import SpectralRegularisation.Implementation.FastL1SweepOuterLoopWork
public import SpectralRegularisation.Implementation.FastL1SweepSetupWork
public import SpectralRegularisation.Implementation.FastL1SweepAuditWork

@[expose] public section

/-! Complete fixed178-instruction sweep from its ordinary input metadata,
stored X rows and actually constructed empty Y tree. The source model is
the already derived generator/sorter history. This is an internal
compositional endpoint, not an extra raw-input assumption. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepRoot
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory NLAFastL1TreeParentLoopData
  NLAFastL1TreeMeaning NLAFastL1GeneratedPointMath NLAFastL1SweepCandidates NLAFastL1SweepOutputMath
  NLAFastL1SweepSourceModel NLAFastL1SweepProgram NLAFastL1SweepData NLAFastL1SweepSetup NLAFastL1SweepOuterLoop

theorem sweepProgram_correct (n xBase outBase treeBase D source : ℕ) (original : ℕ → ℝ) (sx sy : ℝ)
    (xs ys : List Record) (xLabels yLabels : ℕ → ℕ) (s : MachineState) (hp : s.pc=0)
    (hModel : Model n source original sx sy xs ys xLabels yLabels)
    (hInputs : Inputs n xBase outBase treeBase D s) (hRead : ReadsRows s.memory xBase xs)
    (hBound : Boundaries (2^D) ys treeBase 0 s.memory)
    (hEmpty : Full D n treeBase yLabels (score original source sx sy) ∅ s.memory) (hSize : n ≤ 2^D)
    (hSepXTree : xBase+3*n ≤ treeBase ∨ treeBase+9*(2*2^D-1) ≤ xBase)
    (hSepOutTree : outBase+n ≤ treeBase ∨ treeBase+9*(2*2^D-1) ≤ outBase)
    (hSepOutX : outBase+n ≤ xBase ∨ xBase+3*n ≤ outBase) :
    ∃ ticks final,execute sweepProgram ticks s=some final ∧ Halted sweepProgram final ∧
      (∀ q,q<n → Result (score original source sx sy) (fun t=>s.memory (outBase+t))
        (candidates n source original sx sy) q (final.memory (outBase+q))) ∧
      (∀ a,(a<treeBase ∨ treeBase+9*(2*2^D-1) ≤ a) → (a<outBase ∨ outBase+n ≤ a) → final.memory a=s.memory a) ∧
      (∀ r,NLAFastL1SweepAudit.KeptIndex r → final.indices r=s.indices r) ∧
      (∀ r,24 ≤ r → final.registers r=s.registers r) ∧
      final.registers 20=s.registers 20 ∧ final.registers 21=s.registers 21 ∧ final.registers 22=s.registers 22 ∧
      ticks ≤ n*(96*D+118)+10 := by
  let baseline:=fun q=>s.memory (outBase+q)
  let ready:=setupState s
  have hStart:=setup_outer n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline s
    hInputs hRead hBound hEmpty (fun _ _=>rfl)
  obtain ⟨t,kFinal,final,hRest,hHalt,hFinal,hLow,hHigh,hOutside,ht⟩:=
    outer_suffix_correct n n xBase outBase treeBase D source 0 0 original sx sy xs ys xLabels yLabels baseline ready
      hModel (by omega) rfl hStart hSize hSepXTree hSepOutTree hSepOutX
  have hAll : execute sweepProgram (9+t) s=some final:=by
    rw [execute_add,setup_execute s hp,Option.bind_some]
    exact hRest
  have hOriginal : ∀ q,q<n → ∃ g,g<n ∧ xLabels g=q:=by
    intro q hq
    obtain ⟨g,hg,hLabel,hRecord⟩:=hModel.x_original q hq
    exact ⟨g,by simpa only [hModel.x_length] using hg,hLabel⟩
  have hResults:=processed_final n outBase xLabels (score original source sx sy) baseline
    (candidates n source original sx sy) final.memory hOriginal hFinal.shared.outputs
  have hSetupMemory : ready.memory=s.memory:=by
    simp [ready,setupState,NLANaturalIndexCode.run_memory]
  obtain ⟨hI,hR,hTwenty,hTwentyOne,hTwentyTwo⟩:=NLAFastL1SweepAudit.execution_frames s final (9+t) hAll
  have hTime : 9+t ≤ n*(96*D+118)+10:=by
    calc
      9+t ≤ 9+(n*(52*D+74)+(n-0)*(44*D+44)+1):=Nat.add_le_add_left ht 9
      _ = n*(96*D+118)+10:=by simp only [Nat.sub_zero];ring
  exact ⟨9+t,final,hAll,hHalt,hResults,fun a hTree hOut=>(hOutside a hTree hOut).trans (congrFun hSetupMemory a),
    hI,hR,hTwenty,hTwentyOne,hTwentyTwo,hTime⟩

end NLAFastL1SweepRoot
end
