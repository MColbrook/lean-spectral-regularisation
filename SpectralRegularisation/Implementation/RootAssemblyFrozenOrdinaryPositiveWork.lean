module

public import SpectralRegularisation.Implementation.RootAssemblyFrozenPublicReturnWork
public import SpectralRegularisation.Implementation.RootAssemblyOrdinaryFrozenStopWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootLocalStagePotential
  NLARootReferenceContinuation NLARootRecurrentSelector NLARootAssemblyPrivateArena NLARootAssemblyPrivateDescent
  NLARootAssemblyChildReceiver NLARootAssemblyPrivateReturn NLARootAssemblyGridOrigin NLARootLiteralFirstSelection
open scoped Matrix.Norms.L2Operator

/-- The protected execution is constructed internally from a single genuine
halted ordinary prefix. Every published field comes from that same input. -/
theorem publish_frozen_ordinary_positive (child:Program) (Paid:ℕ→ℝ→ℕ→Prop)
    (Post:(d:ℕ)→CMatrix d→ℝ→Output d→Prop)
    (solves:∀ (d:ℕ) (X:CMatrix d) (δ:ℝ),0<d → ‖X‖≤1 → 0<δ → δ<1/2 →
       ∃ (u:ℕ) (out:MachineState),execute child u (initialState d X δ)=some out ∧ Halted child out ∧
         Paid d δ u ∧ ChildOutput X δ (decodeOutput d out.memory) ∧ Post d X δ (decodeOutput d out.memory)):
    ∀ (pre:Program) {p:Parameters} {A:CMatrix p.n} {t:ℕ} {s:MachineState} {scores:Fin p.n→ℝ} {flags:Finset (Fin p.n)},
      FrozenStop pre p A t s scores flags → 0<flags.card →
      ∃ (ticks u m:ℕ) (last par f:MachineState) (hm:m≤p.n) (e:Fin m ↪ Fin p.n) (z:ℂ),
        let o:=response 0 (NLALiteralInputCopy.length p.n) (p.n-m) f
        execute (correctedPublication (selectProgram pre) child) ticks (initialState p.n A p.delta)=some last ∧ Halted (correctedPublication (selectProgram pre) child) last ∧
        ticks≤2*(6*NLALiteralInputCopy.length p.n+17+3*t)+6*u+1000000*(p.n+1)^3 ∧ Paid (p.n-m) (p.delta/64) u ∧
        m+s.indices 114013=p.n ∧ 0<p.n-m ∧ p.n-m<p.n ∧ (p.depth=0 → (p.n-m)^1000≤p.n^947) ∧ (p.depth=1 → (p.n-m)^50≤p.n^39) ∧
        ChildOutput (childMatrix p.n m par) (p.delta/64) o ∧ Post (p.n-m) (childMatrix p.n m par) (p.delta/64) o ∧
        decodeOutput p.n last.memory=assembledOutput hm A s par e o z ∧
        StageEstimate p A (decodeOutput p.n last.memory) (childMatrix p.n m par) o :=by
  intro pre p A t s scores flags stop pos
  obtain ⟨phys,ep,hp,sim,clean⟩:=stop.protected
  exact publish_frozen_child_timed child Paid Post solves (selectProgram pre) stop.installed stop.normalized
    stop.accelerated stop.nonnegative stop.marked stop.tolerance stop.spans pos stop.count ep hp sim clean
end NLARootIndividualReference
end
