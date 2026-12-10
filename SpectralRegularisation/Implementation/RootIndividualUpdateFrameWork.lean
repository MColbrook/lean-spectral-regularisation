module

public import SpectralRegularisation.Implementation.RootIndividualPhaseReferenceFrameWork
public import SpectralRegularisation.Implementation.RootIndividualPostupdateCoordinatesWork

@[expose] public section

/-! Recover the full old-memory frame and high slot values from any
halted execution of the actual pair update. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLAIndividualMatrixVector NLARootFirstIndividualGain NLARootFirstIndividualUpdate

theorem update_frame {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    {be : UniformBackend} {p : Parameters} {ticks arena Ab A j : ℕ}
    {A0 : CMatrix p.n} {δ : ℝ} {seed : Program} {sel dirs pi ini a : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPhase.Result be p.n A0 δ seed p sel dirs pi ini a ticks arena Ab A j z)
    {t : ℕ} {b : MachineState} (ex : execute (pairProgram sch) t {a with pc:=0}=some b) (hh : Halted (pairProgram sch) b) :
    a.indices 31≤b.indices 31 ∧ (∀ i,i < a.indices 31 → b.memory i=a.memory i) ∧
      (∀ i,90000 ≤ i → (i < 111000 ∨ 112000 ≤ i) → (i < 127201 ∨ 127205 < i) → b.indices i=a.indices i) ∧
      ∀ i,10 ≤ i → b.registers i=a.registers i := by
  obtain ⟨esp,_,us,vs,_⟩:=phase_inputs h
  obtain ⟨v,f,run,halt,_,_,lo,mid,up,mem,ind,regs,_⟩:=pair_call sch hq {a with pc:=0} rfl
    h.dimension h.reference.b_span esp us vs
  obtain ⟨_,same⟩:=execute_halted_trace_unique _ _ _ _ _ _ run ex halt hh
  subst f
  change a.indices 31≤b.indices 127205 at lo
  exact ⟨by omega,mem,ind,regs⟩

end NLARootIndividualReference
end
