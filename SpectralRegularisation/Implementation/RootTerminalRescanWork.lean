module

public import SpectralRegularisation.Implementation.RootTerminalReadyReferenceWork
public import SpectralRegularisation.Implementation.RootTerminalReturnFrameWork
public import SpectralRegularisation.Implementation.RootLiteralTerminalReferenceWork
public import SpectralRegularisation.Implementation.RootRecurrentRawSelectorWork

@[expose] public section

/-! A fixed executable rescans the installed eigensystem after a first
terminal update. The comparison uses the original phase parameters and the
newly computed column, row and nearest-gap data. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 1800
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLARootGeneralGenerator NLARootRecurrentSelector
  NLARootSelectorParameters NLABalancedRecoveryStageSequence NLARootReferenceContinuation
  NLARootIndividualReference NLARootLiteralFirstSelection NLARootTerminalExecution NLARootTerminalPhase
open scoped Matrix.Norms.L2Operator

def rescanProgram {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) :=
  sequenceProgram (guarded (referenceProgram sch be)) secondSelector

structure TerminalRescan (p : Parameters) (A B E : CMatrix p.n) (b ready f : MachineState) : Prop where
  installed : TerminalReturn p A B E b
  radius : ready.registers 114000=p.radius
  threshold : ready.registers 114001=if p.n<1048576 then Qterm p else Q p
  allowed : ready.indices 114004=if p.n<1048576 then 0 else paperM p.n 0
  scores : ∀ i : Fin p.n,NLAIndividualReferenceSelector.score ready i=
    (‖basisProjector (physicalX p.n b) (physicalW p.n b) i‖/NLASpectralBounds.nearestGap (physicalValues p.n b) i)^2
  output : NLAIndividualReferenceSelectorWeightRoot.Result ready f
  dimension : ready.indices 0=p.n

theorem terminal_rescan_pc {p : Parameters} {A B E : CMatrix p.n} {b ready f : MachineState}
    (h : TerminalRescan p A B E b ready f) (k : ℕ) : TerminalRescan p A B E b ready {f with pc:=k} :=
  {h with output:=⟨NLAIndividualReferenceSelectorWeightData.cache_pc_transfer h.output.cache k,h.output.decision⟩}

attribute [local irreducible] referenceProgram guarded secondSelector
theorem terminal_rescan {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    (p : Parameters) {A : CMatrix p.n} {δ : ℝ} {seed : Program} {s : MachineState}
    (h : Result p.n A δ seed p s) (flag : s.indices 120190=3) (normA : ‖A‖≤1) :
    ∃ (u v : ℕ) (dir b ready f : MachineState) (i : Fin p.n) (Ab bud : ℕ) (z : ℂ),
      execute (guarded (referenceProgram sch be)) u {s with pc:=0}=some b ∧ Halted (guarded (referenceProgram sch be)) b ∧
      execute (rescanProgram sch be) (u+1+v) {s with pc:=0}=some f ∧ Halted (rescanProgram sch be) f ∧
      (u:ℝ)≤firstReferenceCost q R be C p.n p.L (s.indices 31) Ab bud+11 ∧
      v≤10+1000*(p.n+1)^2+1000*((p.n+1)^2+(p.n+1)*(NLAIndividualReferenceSelector.depth ready+1)) ∧
      (1≤Ab ∧ Ab≤2 ∧ bud≤2*Ab) ∧ Directions p.n s dir i ∧
      TerminalRescan p A (NLARootFirstIndividualPencil.B p.n dir)
        (((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir) b ready f := by
  obtain ⟨t,dir,a,i,Ab,bud,z,ea,ha,ct,budget,d,M,spans,close,norm,gain⟩:=
    terminal_reference_ready sch hq adopt be p h flag normA
  obtain ⟨b,eb,hb,mem,rr,tt,mm,_,ix⟩:=guarded_run (referenceProgram sch be) s a t ea ha
  have installed0 : TerminalReturn p A (NLARootFirstIndividualPencil.B p.n dir)
      (((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir) a :=
    ⟨M,spans,by rwa [h.parameter_delta],norm,gain⟩
  have installed:=terminal_return_frame installed0 mem ix
  have ref:=installed.materialized
  obtain ⟨v,r,f,ef,hf,cv,rn,rm,rad,thr,words,kernel,_⟩:=physical_selection b p.n ref.dimension p.order installed.spans ref.left_inverse
  have ex:=execute_sequence _ _ _ _ _ _ _ eb hb ef
  have halt:=halted_sequence (guarded (referenceProgram sch be)) secondSelector f hf
  have allowed:=rm.trans (mm.trans h.allowed_bad)
  rw [h.m_value] at allowed
  have post : TerminalRescan p A (NLARootFirstIndividualPencil.B p.n dir)
      (((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir) b r f :=
    ⟨installed,rad.trans (rr.trans h.selector_radius),thr.trans (tt.trans h.threshold),allowed,
      intrinsic_score p.order b r rn ref.injective words,kernel,rn⟩
  refine ⟨_,v,dir,b,r,_,i,Ab,bud,z,eb,hb,ex,halt,?_,cv,budget,d,terminal_rescan_pc post _⟩
  change (t:ℝ)≤firstReferenceCost q R be C p.n p.L (s.indices 31) Ab bud at ct
  push_cast
  linarith only [ct]
end NLARootTerminalContinuation
end
