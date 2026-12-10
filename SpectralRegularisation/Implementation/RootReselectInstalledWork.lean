module

public import SpectralRegularisation.Implementation.RootGuardSelectorParametersWork
public import SpectralRegularisation.Implementation.RootInstalledReferenceFrameWork
public import SpectralRegularisation.Implementation.RootRecurrentIntrinsicScoreWork
public import SpectralRegularisation.Implementation.RootFirstInstalledBootstrapWork

@[expose] public section

/-! The second selector uses the original phase radius and cutoff, and scores
the installed eigenpairs against their actual nearest-neighbour gaps. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1800
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLARootGeneralGenerator NLARootRecurrentSelector
  NLARootSelectorParameters NLABalancedRecoveryStageSequence NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator BigOperators

def reselectProgram {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) :=
  sequenceProgram (guarded (installedProgram sch be)) secondSelector

structure SelectedAgain (p : Parameters) (A : CMatrix p.n) (dir : MachineState) (z : ℂ)
    (b ready f : MachineState) : Prop where
  installed : Installed p A dir z b
  radius : ready.registers 114000=p.radius
  threshold : ready.registers 114001=if p.n<1048576 then Qterm p else Q p
  allowed : ready.indices 114004=if p.n<1048576 then 0 else paperM p.n 0
  perturbation : ‖physicalB p.n b-A‖<p.delta/3
  error_proxy : frob (physicalE p.n b)<p.delta/(2:ℝ)^10
  discr : G0 p<‖(physicalB p.n b).charpoly.discr‖
  scores : ∀ i : Fin p.n,NLAIndividualReferenceSelector.score ready i=
    (‖basisProjector (physicalX p.n b) (physicalW p.n b) i‖/NLASpectralBounds.nearestGap (physicalValues p.n b) i)^2
  output : NLAIndividualReferenceSelectorWeightRoot.Result ready f
  dimension : ready.indices 0=p.n

theorem selected_pc {p : Parameters} {A : CMatrix p.n} {dir b ready f : MachineState} {z : ℂ}
    (h : SelectedAgain p A dir z b ready f) (k : ℕ) : SelectedAgain p A dir z b ready {f with pc:=k} :=
  {h with output:=⟨NLAIndividualReferenceSelectorWeightData.cache_pc_transfer h.output.cache k,h.output.decision⟩}

attribute [local irreducible] installedProgram guarded secondSelector

theorem reselect_individual {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A : CMatrix p.n} {δ : ℝ} {seed : Program} {sel dir : MachineState} {dt : ℕ}
    (h : NLARootFirstIndividualCall.Result p.n A δ seed p sel dir dt) (flag : sel.indices 120190=1) (normA : ‖A‖≤1) :
    ∃ (u v : ℕ) (b ready f : MachineState) (z : ℂ),
      execute (guarded (installedProgram sch be)) u {dir with pc:=0}=some b ∧ Halted (guarded (installedProgram sch be)) b ∧
      execute (reselectProgram sch be) (u+1+v) {dir with pc:=0}=some f ∧ Halted (reselectProgram sch be) f ∧
      (u:ℝ)≤referenceCost q R be C p.n p.L (dir.indices 31)+40+(18*p.n*p.n:ℕ) ∧
      v≤10+1000*(p.n+1)^2+1000*((p.n+1)^2+(p.n+1)*(NLAIndividualReferenceSelector.depth ready+1)) ∧
      SelectedAgain p A dir z b ready f := by
  obtain ⟨t,s,z,es,hs,cs,m⟩:=first_installed sch hq be adopt h flag normA
  obtain ⟨b,eb,hb,mem,rr,tt,mm,policy,ix⟩:=guarded_run (installedProgram sch be) dir s t es hs
  have installed:=installed_frame m mem ix
  have ref:=installed.1
  have spans:=installed.2.1
  obtain ⟨v,r,f,ef,hf,cv,rn,rm,rad,thr,words,kernel,_⟩:=physical_selection b p.n ref.dimension p.order spans ref.left_inverse
  have ex:=execute_sequence _ _ _ _ _ _ _ eb hb ef
  have halt:=halted_sequence (guarded (installedProgram sch be)) secondSelector f hf
  obtain ⟨eproxy,dist,_,discr,_⟩:=installed_bootstrap h normA installed
  have rad' := rad.trans (rr.trans ((h.reals.2 114000 (by decide) (by decide) (by decide)).trans h.first_selection.selector_radius))
  have thr' := thr.trans (tt.trans ((h.reals.2 114001 (by decide) (by decide) (by decide)).trans h.first_selection.threshold))
  have allow:=rm.trans (mm.trans ((h.high_indices 114004 (by decide) (Or.inr (by decide)) (Or.inl (by decide))).trans h.first_selection.allowed_bad))
  rw [h.first_selection.m_value] at allow
  have post : SelectedAgain p A dir z b r f :=
    ⟨installed,rad',thr',allow,dist,eproxy,discr,intrinsic_score p.order b r rn ref.injective words,kernel,rn⟩
  refine ⟨_,v,b,r,_,z,eb,hb,ex,halt,?_,cv,selected_pc post _⟩
  push_cast at cs ⊢
  linarith only [cs]

end NLARootIndividualReference
end
