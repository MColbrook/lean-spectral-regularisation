module

public import SpectralRegularisation.Implementation.RootBatchNormalizedTargetPortFrameWork
public import SpectralRegularisation.Implementation.RootBatchRouteOriginalTargetNormWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAResolventTrueVectors NLARootGeneralCandidate
open scoped Matrix.Norms.L2Operator
def gatherAndSaveTarget (side:Bool):=sequenceProgram (gatherNormalizedTarget side) (writeTargetScale side)
theorem save_computed_target_scale {a f:MachineState} {t:ℕ} {side:Bool} {P:ℝ} {base width:ℕ}
    (pc:a.pc=0) (go:execute (gatherNormalizedTarget side) t a=some f) (done:Halted (gatherNormalizedTarget side) f)
    (read:f.registers 132605=P) (row:ℕ→ℂ) (data:∀ i<width,NLAPolynomialDegree.readComplex f.memory base i=row i)
    (safe:base+2*width≤scaleWordAddress a side)
    (frame:∀ x,x<a.indices 125 → (x<base ∨ base+2*width≤x) → f.memory x=a.memory x):
    ∃ g,execute (gatherAndSaveTarget side) (t+3) a=some g ∧ Halted (gatherAndSaveTarget side) g ∧
      g.memory (scaleWordAddress a side)=P ∧ (∀ i<width,NLAPolynomialDegree.readComplex g.memory base i=row i) ∧
      (∀ x,x<a.indices 125 → (x<base ∨ base+2*width≤x) → x≠scaleWordAddress a side → g.memory x=a.memory x) ∧
      ∀ k,k∈cofactorTargetPorts → g.indices k=a.indices k:=by
  let c:={f with pc:=0}
  obtain ⟨ex,hh,sc,old,_,idx⟩:=write_target_scale side c rfl
  have F:=normalized_target_ports go
  have same:scaleWordAddress c side=scaleWordAddress a side:=by
    unfold scaleWordAddress;change f.indices _+f.indices _=_
    rw [F _ (by cases side <;> decide),F 143010 (by decide)]
  rw [same] at sc old
  have run:=execute_sequence _ _ _ _ _ _ _ go done ex
  change execute (gatherAndSaveTarget side) (t+1+2) a=_ at run
  refine ⟨_,run,halted_sequence _ _ _ hh,sc.trans read,?_,?_,?_⟩
  · intro i hi;apply Eq.trans _ (data i hi)
    apply NLALocalIterationMixedMomentGeometry.complex_prefix _ _ (scaleWordAddress a side) _ _ (fun x hx=>old x (Nat.ne_of_lt hx)) (by omega)
  · intro x hx beyond ne;exact (old x ne).trans (frame x hx beyond)
  · intro k hk;exact (idx k (by simp [cofactorTargetPorts] at hk;omega)).trans (F k hk)
end NLARootBatch.Packed
end
