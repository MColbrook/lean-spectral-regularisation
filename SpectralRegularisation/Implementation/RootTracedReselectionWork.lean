module

public import SpectralRegularisation.Implementation.RootTracedSecondSelectionWork
public import SpectralRegularisation.Implementation.RootReselectInstalledWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1800
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLARootGeneralGenerator NLARootRecurrentSelector
  NLARootSelectorParameters NLABalancedRecoveryStageSequence NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator BigOperators

attribute [local irreducible] installedProgram guarded secondSelector

theorem reselect_individual_traced {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A : CMatrix p.n} {δ : ℝ} {seed : Program} {sel dir : MachineState} {dt : ℕ}
    (h : NLARootFirstIndividualCall.Result p.n A δ seed p sel dir dt) (flag : sel.indices 120190=1) (normA : ‖A‖≤1) :
    ∃ (u v : ℕ) (b ready f : MachineState) (z : ℂ),
      execute (guarded (installedProgram sch be)) u {dir with pc:=0}=some b ∧ Halted (guarded (installedProgram sch be)) b ∧
      execute (reselectProgram sch be) (u+1+v) {dir with pc:=0}=some f ∧ Halted (reselectProgram sch be) f ∧
      (u:ℝ)≤referenceCost q R be C p.n p.L (dir.indices 31)+40+(18*p.n*p.n:ℕ) ∧
      v≤10+1000*(p.n+1)^2+1000*((p.n+1)^2+(p.n+1)*(NLAIndividualReferenceSelector.depth ready+1)) ∧
      SelectedAgain p A dir z b ready f ∧
      ∃ (ts k : ℕ) (stats raw : MachineState),execute statsCode ts {b with pc:=0}=some stats ∧ ready=input stats ∧
        execute NLAIndividualReferenceSelectorProgram.selectorProgram k ready=some raw ∧
        Halted NLAIndividualReferenceSelectorProgram.selectorProgram raw ∧ raw.memory=f.memory ∧ raw.indices=f.indices := by
  obtain ⟨t,s,z,es,hs,cs,m⟩:=first_installed sch hq be adopt h flag normA
  obtain ⟨b,eb,hb,mem,rr,tt,mm,policy,ix⟩:=guarded_run (installedProgram sch be) dir s t es hs
  have installed:=installed_frame m mem ix
  have ref:=installed.1
  have spans:=installed.2.1
  obtain ⟨v,r,f,ef,hf,cv,rn,rm,rad,thr,words,kernel,_,trace⟩:=traced_selection b p.n ref.dimension p.order spans ref.left_inverse
  have ex:=execute_sequence _ _ _ _ _ _ _ eb hb ef
  have halt:=halted_sequence (guarded (installedProgram sch be)) secondSelector f hf
  obtain ⟨eproxy,dist,_,discr,_⟩:=installed_bootstrap h normA installed
  have rad' := rad.trans (rr.trans ((h.reals.2 114000 (by decide) (by decide) (by decide)).trans h.first_selection.selector_radius))
  have thr' := thr.trans (tt.trans ((h.reals.2 114001 (by decide) (by decide) (by decide)).trans h.first_selection.threshold))
  have allow:=rm.trans (mm.trans ((h.high_indices 114004 (by decide) (Or.inr (by decide)) (Or.inl (by decide))).trans h.first_selection.allowed_bad))
  rw [h.first_selection.m_value] at allow
  have post : SelectedAgain p A dir z b r f :=
    ⟨installed,rad',thr',allow,dist,eproxy,discr,intrinsic_score p.order b r rn ref.injective words,kernel,rn⟩
  refine ⟨_,v,b,r,_,z,eb,hb,ex,halt,?_,cv,selected_pc post _,trace⟩
  push_cast at cs ⊢
  linarith only [cs]

end NLARootIndividualReference
end
