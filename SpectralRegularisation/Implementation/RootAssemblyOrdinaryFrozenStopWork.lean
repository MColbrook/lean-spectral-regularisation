module

public import SpectralRegularisation.Implementation.RootAssemblyFrozenInstalledPacketWork
public import SpectralRegularisation.Implementation.RootAssemblyFrozenMeasuredCutWork
public import SpectralRegularisation.Implementation.RootAssemblyProtectedPilotWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootLocalStagePotential
  NLARootReferenceContinuation NLARootRecurrentSelector NLARootAssemblyPrivateArena NLARootAssemblyPrivateDescent
open scoped Matrix.Norms.L2Operator

/-- A halted ordinary prefix has installed the corrected reference while preserving the
original score threshold, positive/zero count and the live arrays needed for publication. -/
structure FrozenStop (pre:Program) (p:Parameters) (A:CMatrix p.n) (t:ℕ) (s:MachineState)
    (scores:Fin p.n→ℝ) (flags:Finset (Fin p.n)):Prop where
  run:execute pre t (initialState p.n A p.delta)=some s
  halt:Halted pre s
  installed:FrozenInstalled p A scores flags s
  normalized:‖A‖≤1
  accelerated:accelerated p
  nonnegative:∀ i,0≤scores i
  marked:∀ i,i∈flags ↔ 4*M p<scores i
  tolerance:s.registers 90000=p.delta
  spans:StoredSpans p.n s.indices
  count:flags.card≤paperM p.n p.depth

theorem FrozenStop.protected {pre:Program} {p:Parameters} {A:CMatrix p.n} {t:ℕ} {s:MachineState}
    {scores:Fin p.n→ℝ} {flags:Finset (Fin p.n)} (h:FrozenStop pre p A t s scores flags):
    let a:=NLALiteralInputCopy.length p.n
    ∃ phys,execute (selectProgram pre) (6*a+17+3*t) (initialState p.n A p.delta)=some phys ∧
      Halted (selectProgram pre) phys ∧
      Sim 0 a (initialState p.n A p.delta).memory {s with pc:=0} {phys with pc:=0} ∧ Clean 1 a phys:=by
  intro a
  obtain ⟨phys,ex,hh,sim,clean⟩:=protected_pilot A p.delta pre s h.run h.halt
  exact ⟨phys,ex,hh,sim,clean 1 (by decide)⟩
end NLARootIndividualReference
end
