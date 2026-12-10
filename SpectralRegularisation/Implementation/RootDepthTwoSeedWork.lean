module

public import SpectralRegularisation.Implementation.RootDepthTwoRadiusWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootDepthTwo
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
  NLARootTerminalCompact NLARootReferenceContinuation NLARootIndividualReference
  NLARootLiteralFirstSelection NLARootRecurrentSelector
open scoped Matrix.Norms.L2Operator

theorem RadiusFrame.port {s f : MachineState} (frame : RadiusFrame s f) (j : ℕ)
    (safe : j≤91010 ∨ 118000≤j) : f.indices j=s.indices j :=
  frame.indices j (by omega) (by omega) (by omega) (by omega) (by omega)

theorem RadiusFrame.layout {n : ℕ} {s f : MachineState} (frame : RadiusFrame s f)
    (layout : Layout n s) : Layout n f :=
  ⟨(frame.port _ (by decide)).trans layout.dimension,(frame.port _ (by decide)).trans layout.proxy,
    (frame.port _ (by decide)).trans layout.right,(frame.port _ (by decide)).trans layout.inverse,
    (frame.port _ (by decide)).trans layout.nodes,(frame.port _ (by decide)).trans layout.current,
    (frame.port _ (by decide)).trans layout.front⟩

theorem RadiusFrame.views {n : ℕ} {initial s f : MachineState} (frame : RadiusFrame s f)
    (v : SeedViews n initial s) : SeedViews n initial f := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [physicalB,frame.memory,frame.port 120001 (by decide)] using v.current
  · simpa only [physicalE,frame.memory,frame.port 118000 (by decide)] using v.proxy
  · simpa only [physicalX,frame.memory,frame.port 120002 (by decide)] using v.right
  · simpa only [physicalW,frame.memory,frame.port 120003 (by decide)] using v.inverse
  · simpa only [physicalValues,frame.memory,frame.port 120004 (by decide)] using v.nodes

theorem retarget_seed {p : Parameters} {r : ℝ} (a : RadiusAt p r) {s : MachineState}
    {A base : CMatrix p.n} (mat : Materialized p base 0 s) (fit : InstalledNorms p s)
    (seed : TerminalSeed p A base) (ledger : TerminalLedger p base 0 ⟨physicalB p.n s,physicalE p.n s⟩) :
    Materialized (terminal p r a) base 0 s ∧ InstalledNorms (terminal p r a) s ∧
    TerminalSeed (terminal p r a) A base ∧
    TerminalLedger (terminal p r a) base 0 ⟨physicalB p.n s,physicalE p.n s⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · cases mat;constructor <;> assumption
  · cases fit;constructor <;> assumption
  · cases seed;constructor <;> assumption
  · cases ledger;constructor <;> assumption

theorem depth_two_seed {p : Parameters} {a s f : MachineState} {A : CMatrix p.n} {δ : ℝ} {seedCode : Program}
    (history : Result p.n A δ seedCode p a) (normA : ‖A‖≤1) (view : SeedViews p.n a s)
    (layout : Layout p.n s) (params : LoopControls p s) (rad : RadiusAt p (f.registers 106180))
    (frame : RadiusFrame s f) :
    let q:=terminal p (f.registers 106180) rad
    let base:=matrix p.n a 120001
    Materialized q base 0 f ∧ StoredSpans p.n f.indices ∧ InstalledNorms q f ∧
      TerminalSeed q A base ∧ TerminalLedger q base 0 ⟨physicalB p.n f,physicalE p.n f⟩ ∧
      LoopControls q f := by
  intro q base
  obtain ⟨mat,sp,fit,se,led⟩:=zero_seed_installation history normA (frame.layout layout) (frame.views view)
  obtain ⟨m,i,sd,l⟩:=retarget_seed rad mat fit se led
  exact ⟨m,sp,i,sd,l,frame.delta.trans params.delta,rfl,(frame.port _ (by decide)).trans params.level⟩

#print axioms depth_two_seed
end NLARootDepthTwo
end
