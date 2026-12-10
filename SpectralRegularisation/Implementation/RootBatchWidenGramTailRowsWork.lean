module

public import SpectralRegularisation.Implementation.RootBatchWidenProgrammedRowsWork
public import SpectralRegularisation.Implementation.RootBatchWidenPackedIndexWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace NLARootBatch.MomentEmbed
open DeterministicSpectralRegularisation NLALocalIterationMixedMomentLoopCode

local instance (k:ℕ) : Decidable (rowKeeps k):=by unfold rowKeeps;infer_instance
local instance (c k:ℕ) : Decidable (sweepRegs c k):=by unfold sweepRegs;infer_instance
def gramTailRows:=code 187517 187500 187518 (physicalRow .tail)
def gramTargetBase (B m i:ℕ):ℕ:=B+2*(i*((m+1)*(m+1)))
theorem widen_gram_tail (a:MachineState)(pc:a.pc=0)(n m i:ℕ)(width:a.indices 187500=m)
    (target:a.indices 187516=i)(hi:i<n)(start:a.indices 187517=0)(unit:a.indices 187518=1)
    (room:a.indices 187511+2*(n*(m*m))≤a.indices 187514):
    let B:=gramTargetBase (a.indices 187514) m i+2*(m+1)
    let V:=packedValue (m+1) (fun r=>expandedGram a.memory (a.indices 187511) (a.indices 187512) m i (r+1))
    ∃ t f,execute gramTailRows t a=some f ∧ Halted gramTailRows f ∧ t≤m*(19*m+62)+1 ∧
      RowFrame (sweepRegs 187517) realKeeps a f ∧ WordBlock a.memory f.memory B (m*(m+1)) V:=by
  intro B V
  apply programmed_rows .tail 187517 187500 187518 m m B V a pc start width unit
    (by decide) (by decide) (by decide) width (by decide)
  intro r b hr cursor frame prev
  have w:b.indices 187500=m:=(frame.ix _ (by decide)).trans width
  have ix:b.indices 187516=i:=(frame.ix _ (by decide)).trans target
  have src:b.indices 187511=a.indices 187511:=frame.ix _ (by decide)
  have dst:b.indices 187514=a.indices 187514:=frame.ix _ (by decide)
  have source:rowSource .tail b=a.indices 187511+2*((i*m+r)*m):=by simp [rowSource,inputOffset,originalPort,src,w,ix,cursor]
  have out:rowOutput .tail b=B+2*(r*(m+1)):=by
    simp only [rowOutput,outputOffset,expandedPort,dst,w,ix,cursor,B,gramTargetBase];ring
  have small:i*m+r<n*m:=by have:=last_row_within (m:=m) hi;omega
  have high:=last_row_within (m:=m) small
  rw [Nat.mul_assoc] at high
  have begin:a.indices 187514≤B:=by dsimp [B,gramTargetBase];omega
  have safe:a.indices 187511+2*((i*m+r)*m)+2*m≤B:=by omega
  refine ⟨Or.inr (by rw [source,out];simp [copyCount];omega),out,?_⟩
  intro k hk;change _=packedValue (m+1) _ (r*(m+1)+k)
  rw [packed_at _ _ _ hk]
  cases k with
  | zero => rfl
  | succ j =>
    have jlt:j<m:=by omega
    simp only [physicalRowValue,copyCount,reduceCtorEq,ite_false,w,if_pos jlt,source,expandedGram]
    rw [read_shift]
    exact read_before (fun x hx=>prev.away x (Or.inl hx)) (by omega)
end NLARootBatch.MomentEmbed
end
