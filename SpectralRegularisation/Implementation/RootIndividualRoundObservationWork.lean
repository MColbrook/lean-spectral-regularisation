module

public import SpectralRegularisation.Implementation.RootReusableCorrectedRescanWork
public import SpectralRegularisation.Implementation.RootTerminalInductiveLedgerWork
public import SpectralRegularisation.Implementation.RootRepeatedIndividualMassWork

@[expose] public section

/-! A scan of an arbitrary retained reference. The seed can be separated
from this reference by any number of accepted corrections. The energy and
error terms are those of the terminal ledger, shared by every branch with
at least unit gain. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootRecurrentSelector NLARootTerminalContinuation NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator BigOperators

structure RoundObservation (p : Parameters) (A base : CMatrix p.n) (k : ℕ)
    (b ready f : MachineState) : Prop where
  seed : TerminalSeed p A base
  ledger : TerminalLedger p base k ⟨physicalB p.n b,physicalE p.n b⟩
  dimension : b.indices 0 = p.n
  live : NLARootReferenceContinuation.StoredSpans p.n b.indices
  normalized : InstalledNorms p b
  left_inverse : physicalW p.n b * physicalX p.n b = 1
  right_inverse : physicalX p.n b * physicalW p.n b = 1
  diagonalization : physicalB p.n b = physicalX p.n b * diagonal (physicalValues p.n b) * physicalW p.n b
  injective : Function.Injective (physicalValues p.n b)
  scan_dimension : ready.indices 0 = p.n
  radius : ready.registers 114000 = p.radius
  threshold : ready.registers 114001 = if p.n<1048576 then Qterm p else Q p
  allowance : ready.indices 114004 = if p.n<1048576 then 0 else paperM p.n p.depth
  scores : ∀ i : Fin p.n, NLAIndividualReferenceSelector.score ready i =
    (‖basisProjector (physicalX p.n b) (physicalW p.n b) i‖ /
      NLASpectralBounds.nearestGap (physicalValues p.n b) i)^2
  result : NLAIndividualReferenceSelectorWeightRoot.Result ready f
  frame : Frame b f

theorem observe_round {p : Parameters} {A base trial proxy : CMatrix p.n} {k : ℕ}
    (b : MachineState) (seed : TerminalSeed p A base)
    (ledger : TerminalLedger p base k ⟨physicalB p.n b,physicalE p.n b⟩)
    (m : Materialized p trial proxy b) (live : NLARootReferenceContinuation.StoredSpans p.n b.indices) (normalized : InstalledNorms p b)
    (rad : b.registers 114000 = p.radius)
    (thr : b.registers 114001 = if p.n<1048576 then Qterm p else Q p)
    (mode : b.indices 114004 = if p.n<1048576 then 0 else paperM p.n p.depth) :
    ∃ (v : ℕ) (ready f : MachineState), execute secondSelector v {b with pc:=0} = some f ∧
      Halted secondSelector f ∧
      v ≤ 10+1000*(p.n+1)^2+1000*((p.n+1)^2+(p.n+1)*(NLAIndividualReferenceSelector.depth ready+1)) ∧
      RoundObservation p A base k b ready f ∧
      ∃ (ts t : ℕ) (stats raw : MachineState), execute statsCode ts {b with pc:=0}=some stats ∧
        ready=input stats ∧ execute NLAIndividualReferenceSelectorProgram.selectorProgram t ready=some raw ∧
        Halted NLAIndividualReferenceSelectorProgram.selectorProgram raw ∧ raw.memory=f.memory ∧ raw.indices=f.indices := by
  obtain ⟨v,r,f,ev,hv,cv,nd,rm,rr,rt,words,result,_,raw⟩ :=
    traced_selection b p.n m.dimension p.order live m.left_inverse
  have frame := selector_frame m.dimension p.order live m.left_inverse ev hv
  exact ⟨v,r,f,ev,hv,cv,⟨seed,ledger,m.dimension,live,normalized,m.left_inverse,m.right_inverse,
    m.diagonalization,m.injective,nd,rr.trans rad,rt.trans thr,rm.trans mode,
    intrinsic_score p.order b r nd m.injective words,result,frame⟩,raw⟩

theorem observed_individual_mass {p : Parameters} {A base : CMatrix p.n} {k : ℕ}
    {b r f : MachineState} (h : RoundObservation p A base k b r f) (flag : f.indices 114016=1) :
    r.indices 114004 < NLAIndividualReferenceSelector.badCount r ∧
      p.n ≤ ∑ i : Fin p.n, NLAIndividualReferenceSelector.weight r i := by
  have dec := h.result.decision
  rw [flag] at dec
  by_cases stopped : NLAIndividualReferenceSelector.badCount r ≤ r.indices 114004
  · simp [stopped] at dec
  · rw [if_neg stopped] at dec
    have mass : r.indices 0 ≤ NLAIndividualReferenceSelector.totalWeight r := by
      by_contra no
      simp [no] at dec
    rw [h.scan_dimension,NLARootFirstIndividualGain.sum_weights r p.n h.scan_dimension] at mass
    exact ⟨Nat.lt_of_not_ge stopped,mass⟩

end NLARootIndividualReference
end
