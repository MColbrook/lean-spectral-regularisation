module


public import SpectralRegularisation.Implementation.RootAssemblyCoordinateProbeLoopsWork

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace NLARootAssemblyCoordinateDecision
open DeterministicSpectralRegularisation NLARootSeedGramSchmidt
open NLARootSeedPhysicalGramMath NLARootSeedPhysicalGramVector NLARootSeedPhysicalGramProgram
open NLARootSeedPhysicalGramParameters NLARootSeedPhysicalGramState
open NLAVectorProjectionEuclidean NLABalancedRecoveryStageSequence
open NLARootAssemblyCoordinateTrial NLARootAssemblyCoordinateProbe
open scoped Classical

def flagProgram : Program := [.literal 4 0 1,.branchEQ 64 4 2 4,
  .indexLiteral 147610 0 3,.halt,.indexLiteral 147610 1 5,.halt]

def flagState (s : MachineState) : MachineState :=
  {s with
    pc := if s.registers 64=0 then 3 else 5
    registers := Function.update s.registers 4 0
    indices := Function.update s.indices 147610 (if s.registers 64=0 then 0 else 1)}

theorem flag_run (s : MachineState) :
    execute flagProgram 3 {s with pc:=0}=some (flagState s) ∧ Halted flagProgram (flagState s) := by
  by_cases h : s.registers 64=0 <;> simp [flagState,flagProgram,execute,step,Halted,h]

def normAndFlag : Program := sequenceProgram testProgram flagProgram
def coordinateProgram : Program := sequenceProgram probeProgram normAndFlag

/-- A complete zero-test RAM program for a trial column with no independence
requirement on that column or the unused tail. It preserves source and output
word ranges and reports acceptance in the exact natural register 147610. -/
theorem coordinate_test_full (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n)
    (hc : ∀ i,c i ≠ 0) (s : MachineState) (pc : s.pc=0)
    (params : Parameters n source output reference residual frontier s)
    (counter : s.indices 92010=j.val)
    (sourceWord : ∀ i : Fin n, matrixColumn n source s.memory i=f i)
    (prev : ∀ i : Fin n, i.val<j.val → outputColumn n output s.memory i=scaledGram f c i) :
    ∃ t final, execute coordinateProgram t s=some final ∧ Halted coordinateProgram final ∧
      t≤(44*n+28)*j.val+26*n+31 ∧
      (∀ a,a<reference ∨ frontier≤a → final.memory a=s.memory a) ∧
      final.registers 64=‖partialResidual (scaledGram f c) f j j.val‖^2 ∧
      Parameters n source output reference residual frontier final ∧ final.indices 92010=j.val ∧
      vector n 1 residual final.memory=partialResidual (scaledGram f c) f j j.val ∧
      (∀ i : ℕ, 150000 ≤ i → final.indices i=s.indices i) ∧
      (∀ i : ℕ, 200 ≤ i → final.registers i=s.registers i) ∧
      final.indices 147610=(if f j∈Submodule.span ℂ (f '' Set.Iio j) then 0 else 1) := by
  classical
  let start := {s with pc:=address 2}
  obtain ⟨gathered,eg,pg,hg⟩ := NLARootSeedPhysicalGramGatherLoop.probe_gather_correct
    n source output reference residual frontier j.val start rfl (params.pc_transfer _) counter j.isLt
  have jg : gathered.indices 92010=j.val := (hg.indices _ (Or.inl (by decide))).trans counter
  have hgref:=(gathered_reference_vector _ _ _ _ _ _ j start gathered hg).trans (sourceWord j)
  have hgres:=(gathered_residual_vector _ _ _ _ _ _ j start gathered hg).trans (sourceWord j)
  have hgprev (i : Fin n) (hi : i.val<j.val) :
      outputColumn n output gathered.memory i=scaledGram f c i := by
    have h := output_column_prefix_eq n output reference gathered.memory start.memory
      (by rw [params.reference_eq]) (fun a ha=>hg.memory a (Or.inl ha)) i
    exact h.trans (prev i hi)
  obtain ⟨ti,probed,ei,pi,cost,hp⟩ := NLARootSeedPhysicalGramInnerLoop.probe_initialized_inner_loop
    _ _ _ _ _ _ f c j gathered pg hg.toParameters jg hgref hgres hgprev
  have eg' := NLAScalarTrialSelector.execute_trans probeProgram 1 (16*n+7) s start gathered (probe_enter s pc) eg
  have probe := NLAScalarTrialSelector.execute_trans probeProgram (1+(16*n+7)) ti s gathered probed eg' ei
  obtain ⟨tested,et,ht,mem,value⟩ := squared_test n residual probed hp.count hp.residualWord hp.zero
  rw [hp.residual_vector] at value
  have zero : tested.registers 64=0 ↔ f j ∈ Submodule.span ℂ (f '' Set.Iio j) := by
    rw [value,←residual_zero_iff f c hc j]; simp
  have flags := flag_run tested
  let flagged := relocateState testProgram.length (flagState tested)
  have eb := execute_sequence testProgram flagProgram {probed with pc:=0} tested (flagState tested) (13+10*n) 3 et ht flags.1
  have hb := halted_sequence testProgram flagProgram (flagState tested) flags.2
  have ex := execute_sequence probeProgram normAndFlag s probed flagged _ _ probe (probe_halted probed pi) eb
  refine ⟨_,relocateState probeProgram.length flagged,ex,halted_sequence _ _ _ hb,by omega,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a ha
    have ha' : a<residual ∨ frontier≤a := by have := params.residual_eq;omega
    exact (congrFun mem a).trans ((hp.memory a ha').trans (hg.memory a ha))
  · change (Function.update tested.registers 4 0) 64=_
    simpa using value
  · apply params.transfer
    intro i hi
    apply execute_keeps_index _ i _ _ _ _ ex
    simp [fixedIndices] at hi
    rcases hi with h|h|h|h|h|h|h|h|h|h <;> subst i <;> unfold programKeepsIndex <;> decide
  · exact (execute_keeps_index _ 92010 _ _ _ (by unfold programKeepsIndex; decide) ex).trans counter
  · change vector n 1 residual tested.memory=_
    rw [mem]; exact hp.residual_vector
  · intro i hi
    exact execute_keeps_index _ i _ _ _ (programIndexWritesBelow_keeps coordinateProgram 150000 i (by unfold programIndexWritesBelow; decide) hi) ex
  · intro i hi
    exact NLARealRegisterFrames.execute_keeps_large_reals coordinateProgram 200 _ _ _ (by unfold NLARealRegisterFrames.programRealWritesBelow; decide) ex i hi
  · change (Function.update tested.indices 147610 (if tested.registers 64=0 then 0 else 1)) 147610=_
    simp [zero]

theorem coordinate_test (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n)
    (hc : ∀ i,c i ≠ 0) (s : MachineState) (pc : s.pc=0)
    (params : Parameters n source output reference residual frontier s)
    (counter : s.indices 92010=j.val)
    (sourceWord : ∀ i : Fin n, matrixColumn n source s.memory i=f i)
    (prev : ∀ i : Fin n, i.val<j.val → outputColumn n output s.memory i=scaledGram f c i) :
    ∃ t final, execute coordinateProgram t s=some final ∧ Halted coordinateProgram final ∧
      t≤(44*n+28)*j.val+26*n+31 ∧
      (∀ a,a<reference ∨ frontier≤a → final.memory a=s.memory a) ∧
      final.registers 64=‖partialResidual (scaledGram f c) f j j.val‖^2 ∧
      final.indices 147610=(if f j∈Submodule.span ℂ (f '' Set.Iio j) then 0 else 1) := by

  obtain ⟨t,o,he,hh,ht,hm,hs,_,_,_,_,_,hb⟩ := coordinate_test_full n source output reference residual frontier f c j hc s pc params counter sourceWord prev
  exact ⟨t,o,he,hh,ht,hm,hs,hb⟩

end NLARootAssemblyCoordinateDecision
end
