module

public import SpectralRegularisation.Implementation.RootBatchQRSignPhaseWordsFromGainWork
public import SpectralRegularisation.Implementation.RootBatchPencilLoggedPhaseWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 16000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Proxy NLARootBatch.Log
def termCapArgs : List Assignment:=[.literal 179078 0,.add 131150 31 179078]
def termCapProgram:=program termCapArgs
def termCapState (s:MachineState):=run termCapArgs s
theorem set_phase_frontier (s : MachineState) (pc : s.pc=0):
    let f:=termCapState s
    execute termCapProgram 2 s=some f ∧ Halted termCapProgram f ∧ f.indices 131150=s.indices 31 ∧ f.memory=s.memory ∧ f.registers=s.registers ∧
    ∀ k,k≠179078 → k≠131150 → f.indices k=s.indices k:=by
  intro f;obtain ⟨go,hh,_⟩:=NLANaturalIndexCode.program_correct termCapArgs s pc
  exact ⟨go,hh,by simp [f,termCapState,termCapArgs,run,applyAssignment,value,destination],run_memory _ _,run_reals _ _,
    fun k q r=>by simp [f,termCapState,termCapArgs,run,applyAssignment,destination,Function.update_of_ne q,Function.update_of_ne r]⟩

structure StoredPenaltyPlanes (n bits : ℕ) (H : ℤ) (M : Bool→ℕ→ℕ→ℤ) (a : MachineState) : Prop where
  dim : a.indices 130800=n
  kb : a.indices 131161=bits
  bias : a.registers 131160=(H:ℝ)
  radix : a.registers 131161=((2^bits:ℕ):ℝ)
  width : a.registers 131162=((2^bits:ℕ):ℝ)^n
  tables : ∀ side,Resident bits n n H (M side) (a.indices (colSlot side)) (a.indices (biasSlot side)) a.memory
  cols : ∀ side,a.indices (colSlot side)+n≤a.indices 31
  biases : ∀ side,a.indices (biasSlot side)+n≤a.indices 31

theorem StoredPenaltyPlanes.ready {n bits : ℕ} {H : ℤ} {M : Bool→ℕ→ℕ→ℤ} {s f : MachineState} (c : StoredPenaltyPlanes n bits H M s)
    (bound : s.indices 31≤f.indices 131150) (mem : ∀ k,k<s.indices 31 → f.memory k=s.memory k)
    (idx : ∀ k,k∈[130800,131161,131162,131163,131164,131165] → f.indices k=s.indices k)
    (reals : ∀ k,k∈[131160,131161,131162] → f.registers k=s.registers k)
    (raw : f.indices 131166+n≤f.indices 131150) (nom : f.indices 131167<f.indices 131150) : PairCache n bits H M f:=by
  have cp (side:Bool): f.indices (colSlot side)=s.indices (colSlot side):=idx _ (by cases side <;> decide)
  have bp (side:Bool): f.indices (biasSlot side)=s.indices (biasSlot side):=idx _ (by cases side <;> decide)
  refine ⟨(idx _ (by decide)).trans c.dim,(idx _ (by decide)).trans c.kb,(reals _ (by decide)).trans c.bias,
    (reals _ (by decide)).trans c.radix,(reals _ (by decide)).trans c.width,?_,?_,?_,raw,nom⟩
  · intro side;rw [cp,bp];exact (c.tables side).transport _ (c.cols side) (c.biases side) mem
  · intro side;rw [cp];exact (c.cols side).trans bound
  · intro side;rw [bp];exact (c.biases side).trans bound
end NLARootBatch.Packed
end
