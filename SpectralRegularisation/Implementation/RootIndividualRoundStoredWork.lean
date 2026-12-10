module

public import SpectralRegularisation.Implementation.RootIndividualRoundControlsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootReferenceContinuation NLARootRecurrentSelector NLABalancedRecoveryStageSequence NLARootTerminalContinuation
open scoped Matrix.Norms.L2Operator

structure StoredRound (p : Parameters) (A base : CMatrix p.n) (k : ℕ) (s : MachineState) : Prop where
  seed : TerminalSeed p A base
  ledger : TerminalLedger p base k ⟨physicalB p.n s,physicalE p.n s⟩
  materialized : ∃ trial proxy : CMatrix p.n, Materialized p trial proxy s
  live : StoredSpans p.n s.indices
  normalized : InstalledNorms p s

theorem stored_round_frame {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {a s : MachineState}
    (h : StoredRound p A base j a) (mem : s.memory=a.memory)
    (ix : ∀ i, i ∈ [0,31,120001,120002,120003,120004,118000] → s.indices i=a.indices i) :
    StoredRound p A base j s := by
  have B : physicalB p.n s=physicalB p.n a := by unfold physicalB; rw [mem,ix _ (by decide)]
  have E : physicalE p.n s=physicalE p.n a := by unfold physicalE; rw [mem,ix _ (by decide)]
  have X : physicalX p.n s=physicalX p.n a := by unfold physicalX; rw [mem,ix _ (by decide)]
  have W : physicalW p.n s=physicalW p.n a := by unfold physicalW; rw [mem,ix _ (by decide)]
  have V : physicalValues p.n s=physicalValues p.n a := by unfold physicalValues; rw [mem,ix _ (by decide)]
  obtain ⟨trial,proxy,m⟩:=h.materialized
  refine ⟨h.seed,by rw [B,E]; exact h.ledger,⟨trial,proxy,?_⟩,?_,?_⟩
  · refine ⟨(ix 0 (by decide)).trans m.dimension,?_,E.trans m.error,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [ix 120001 (by decide),ix 31 (by decide)]; exact m.frontier
    · rw [W,X]; exact m.left_inverse
    · rw [X,W]; exact m.right_inverse
    · rw [B,X,V,W]; exact m.diagonalization
    · rw [V]; exact m.injective
    · rw [B]; exact m.simple
    · rw [B]; exact m.rank
    · rw [B]; exact m.small
    · rw [B]; exact m.retention
  · refine ⟨?_,?_,?_,?_,?_⟩
    all_goals rw [ix _ (by decide),ix 31 (by decide)]
    exacts [h.live.current,h.live.right,h.live.inverse,h.live.nodes,h.live.proxy]
  · exact ⟨fun i=>X ▸ h.normalized.columns i,W ▸ h.normalized.inverse⟩

theorem scan_stored_round {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {b : MachineState}
    (h : StoredRound p A base j b) (controls : RoundControls p b) :
    ∃ (v : ℕ) (r f : MachineState), execute secondSelector v {b with pc:=0}=some f ∧ Halted secondSelector f ∧
      v≤10+1000*(p.n+1)^2+1000*((p.n+1)^2+(p.n+1)*(NLAIndividualReferenceSelector.depth r+1)) ∧
      RoundObservation p A base j b r f := by
  obtain ⟨_,_,m⟩:=h.materialized
  obtain ⟨v,r,f,ev,hv,cv,ob,_⟩:=observe_round b h.seed h.ledger m h.live h.normalized
    controls.scanRadius controls.threshold controls.allowance
  exact ⟨v,r,f,ev,hv,cv,ob⟩

end NLARootIndividualReference
end
