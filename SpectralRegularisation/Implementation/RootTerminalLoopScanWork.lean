module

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

structure LoopScan (p : Parameters) (b r s : MachineState) : Prop where
  dimension : s.indices 0=p.n
  raw_dimension : r.indices 0=p.n
  raw_bad : s.indices 114013=badCount r
  threshold : r.registers 114001=Qterm p
  spans : StoredSpans p.n b.indices
  right_inverse : physicalX p.n b*physicalW p.n b=1
  left_inverse : physicalW p.n b*physicalX p.n b=1
  injective : Function.Injective (physicalValues p.n b)
  scores : ∀ i : Fin p.n,score r i=
    (‖basisProjector (physicalX p.n b) (physicalW p.n b) i‖/NLASpectralBounds.nearestGap (physicalValues p.n b) i)^2
  score_norm : ∀ i : Fin p.n,‖NLAPolynomialDegree.readComplex s.memory (s.indices 114011) i.val‖=score r i
  energies : ∀ i : Fin p.n,
    NLAPolynomialDegree.readComplex s.memory (s.indices 114002) i.val=(columnNormSq p.n b i:ℂ) ∧
    NLAPolynomialDegree.readComplex s.memory (s.indices 114003) i.val=(rowNormSq p.n b i:ℂ)
  frame : Frame b s

theorem loop_scan_scratch {p : Parameters} {b r s : MachineState} (h : LoopScan p b r s) :
    LoopScan p b r (NLARootTerminalLoop.ready s) := by
  let v:=NLARootTerminalLoop.ready s
  have inv (i : ℕ) (hi : i≠6) : v.indices i=s.indices i :=
    Function.update_of_ne hi _ _
  have mem : v.memory=s.memory:=rfl
  change LoopScan p b r v
  refine ⟨(inv _ (by decide)).trans h.dimension,h.raw_dimension,(inv _ (by decide)).trans h.raw_bad,h.threshold,
    h.spans,h.right_inverse,h.left_inverse,h.injective,h.scores,?_,?_,?_⟩
  · intro i
    rw [mem,inv _ (by decide)]
    exact h.score_norm i
  · intro i
    rw [mem,inv _ (by decide),inv _ (by decide)]
    exact h.energies i
  · refine ⟨h.frame.old_memory,?_,?_⟩
    · rw [inv _ (by decide)]
      exact h.frame.grows
    · intro i hi
      have ne : i≠6:=by
        intro e
        subst i
        exact (by decide : ¬referencePort 6) hi
      exact (inv i ne).trans (h.frame.ports i hi)

theorem loop_scan_installed {p : Parameters} {trial proxy : CMatrix p.n} {b : MachineState}
    (m : Materialized p trial proxy b) (spans : StoredSpans p.n b.indices)
    (threshold : b.registers 114001=Qterm p) :
    ∃ (t : ℕ) (r s : MachineState), execute secondSelector t {b with pc:=0}=some s ∧ Halted secondSelector s ∧
      t ≤ 10+1000*(p.n+1)^2+1000*((p.n+1)^2+(p.n+1)*(depth r+1)) ∧ LoopScan p b r s := by
  obtain ⟨t,r,s,ex,halt,cost,rn,_,_,th,words,result,_⟩:=
    physical_selection b p.n m.dimension p.order spans m.left_inverse
  have sc:=intrinsic_score p.order b r rn m.injective words
  refine ⟨t,r,s,ex,halt,cost,result.cache.stable.dimension.trans rn,rn,result.cache.stable.bad,
    th.trans threshold,spans,m.right_inverse,m.left_inverse,m.injective,sc,?_,
    selector_energy_words m.dimension p.order spans m.left_inverse ex halt,
    selector_frame m.dimension p.order spans m.left_inverse ex halt⟩
  intro i
  have raw:=result.cache.stable.score_words i (by rw [rn];exact i.isLt)
  rw [result.cache.stable.score_pointer,raw,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  rw [sc];positivity

end NLARootTerminalContinuation
end
