module

public import SpectralRegularisation.Implementation.RootTerminalRawSelectorEndWork
public import SpectralRegularisation.Implementation.RootTerminalLoopScanWork
public import SpectralRegularisation.Implementation.RootTerminalLoopCompilerWork
public import SpectralRegularisation.Implementation.RootTerminalRescanArgmaxWork
public import SpectralRegularisation.Implementation.RootTerminalRescanEnergyWork
public import SpectralRegularisation.Implementation.RootRecurrentSelectorFrameWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentBasisWork
public import SpectralRegularisation.Implementation.RootCorrectAfterReselectionWork
public import SpectralRegularisation.Implementation.RootFixedRecurrentDirectionsWork

@[expose] public section

/-! A scan of an arbitrary installed physical reference. All observations survive
the guard's reset of scratch index 6 and the change of program counter at a back edge. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootTerminalDirection
  NLARootIndividualReference NLAIndividualReferenceSelector NLARootRecurrentSelector
  NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator

theorem loop_scan_resources {p : Parameters} {trial proxy : CMatrix p.n} {b : MachineState}
    (m : Materialized p trial proxy b) (spans : StoredSpans p.n b.indices)
    (threshold : b.registers 114001=Qterm p) :
    ∃ (t : ℕ) (r s : MachineState), execute secondSelector t {b with pc:=0}=some s ∧ Halted secondSelector s ∧
      t ≤ 10+1000*(p.n+1)^2+1000*((p.n+1)^2+(p.n+1)*(depth r+1)) ∧ r.registers 114000=b.registers 114000 ∧
      s.indices 31=NLALocalIterationCandidateStatisticsData.finalEnd p.n (b.indices 31)+5*p.n+depth r ∧ LoopScan p b r s := by
  obtain ⟨t,r,s,ex,halt,cost,rn,_,rad,th,words,result,_,endp⟩:=
    physical_selection_frontier b p.n m.dimension p.order spans m.left_inverse
  have sc:=intrinsic_score p.order b r rn m.injective words
  refine ⟨t,r,s,ex,halt,cost,rad,(by rw [result.cache.stable.frontier,rn,endp]),result.cache.stable.dimension.trans rn,rn,result.cache.stable.bad,
    th.trans threshold,spans,m.right_inverse,m.left_inverse,m.injective,sc,?_,
    selector_energy_words m.dimension p.order spans m.left_inverse ex halt,
    selector_frame m.dimension p.order spans m.left_inverse ex halt⟩
  intro i
  have raw:=result.cache.stable.score_words i (by rw [rn];exact i.isLt)
  rw [result.cache.stable.score_pointer,raw,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  rw [sc];positivity

#print axioms loop_scan_resources
end NLARootTerminalContinuation
end
