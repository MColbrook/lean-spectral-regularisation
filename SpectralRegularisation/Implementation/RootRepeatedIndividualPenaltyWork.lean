module

public import SpectralRegularisation.Implementation.RootSecondSelectedDirectionsWork
public import SpectralRegularisation.Implementation.RootRepeatedDirectionProxyWork
public import SpectralRegularisation.Implementation.RootGuardPenaltyParametersWork

@[expose] public section

/-! On returning to the individual branch, the subsequent penalty is evaluated
from the surviving physical error proxy and the newly fitted directions. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLARootGeneralGenerator NLARootRecurrentSelector
  NLARootReferenceContinuation NLABalancedRecoveryStageSequence

def repeatedPenalty {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) :=
  sequenceProgram (NLARootPenaltyParameters.guarded (nextDirections sch be)) NLARootRecurrentPenalty.code

theorem repeated_penalty {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend)
    {p : Parameters} {A : CMatrix p.n} {dir b ready f : MachineState} {z : ℂ} {u v : ℕ}
    (h : SelectedAgain p A dir z b ready f)
    (level : dir.indices 91010=p.L) (radius : dir.registers 106180=p.radius) (delta : dir.registers 90000=p.delta)
    (eb : execute (NLARootSelectorParameters.guarded (installedProgram sch be)) u {dir with pc:=0}=some b)
    (hb : Halted (NLARootSelectorParameters.guarded (installedProgram sch be)) b)
    (ef : execute (reselectProgram sch be) (u+1+v) {dir with pc:=0}=some f)
    (hf : Halted (reselectProgram sch be) f) :
    ∃ (d j k : ℕ) (g saved final : MachineState),
      execute (nextDirections sch be) (u+1+v+1+d) {dir with pc:=0}=some g ∧
      NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k ∧
      execute (NLARootPenaltyParameters.guarded (nextDirections sch be)) (5+1+(u+1+v+1+d)+1+4) {dir with pc:=0}=some saved ∧
      execute (repeatedPenalty sch be) ((5+1+(u+1+v+1+d)+1+4)+1+j) {dir with pc:=0}=some final ∧
      Halted (repeatedPenalty sch be) final ∧ d≤5+20000*(p.n+1)^2 ∧ j≤4+80*(p.n+1)^2 ∧
      NLAExponentialWeightCoefficientProgram.coefficientInput final=
        coefficient p (physicalE p.n b) (NLARootRecurrentPenalty.adjusted p.n g) := by
  obtain ⟨d,k,g,eg,hg,cd,res,weights,frame⟩:=next_directions sch be h eb hb ef hf
  have spans:=h.installed.2.1
  have live:=frame_spans frame spans
  have dim:=(frame.ports 0 (by decide)).trans h.installed.1.dimension
  obtain ⟨nd,ps,us,vs,err⟩:=NLARootRecurrentDirection.physical_frame dim live res
  have proxy:=err.trans (read_after_selector frame spans).2.1
  obtain ⟨saved,es,hs,mem,del,rad,lev,_,ix⟩:=NLARootPenaltyParameters.guarded_run _ dir g _ eg hg
  have I (i : ℕ) (hi : i∈[0,31,110014,110015,118000]) : saved.indices i=g.indices i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    apply ix <;> omega
  obtain ⟨j,last,ej,hj,cj,_,val⟩:=NLARootRecurrentPenalty.exact_adjusted_coefficient p saved
    ((I 0 (by decide)).trans nd) (lev.trans level) (del.trans delta) (rad.trans radius)
    (by simpa only [I 118000 (by decide),I 31 (by decide)] using ps)
    (by simpa only [I 110014 (by decide),I 31 (by decide)] using us)
    (by simpa only [I 110015 (by decide),I 31 (by decide)] using vs)
  have pe : physicalE p.n saved=physicalE p.n g:=by simp only [physicalE,mem,I 118000 (by decide)]
  have adj : NLARootRecurrentPenalty.adjusted p.n saved=NLARootRecurrentPenalty.adjusted p.n g:=by
    simp only [NLARootRecurrentPenalty.adjusted,mem,I 110014 (by decide),I 110015 (by decide)]
  rw [pe,proxy,adj] at val
  exact ⟨d,j,k,g,saved,_,eg,res,es,execute_sequence _ _ _ _ _ _ _ es hs ej,halted_sequence _ _ _ hj,cd,cj,val⟩

end NLARootIndividualReference
end
