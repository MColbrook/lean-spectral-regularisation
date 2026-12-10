module

public import SpectralRegularisation.Implementation.RootBatchWidenProgrammedRowsWork
public import SpectralRegularisation.Implementation.RootBatchWidenPackedIndexWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentEmbed
open DeterministicSpectralRegularisation NLALocalIterationMixedMomentLoopCode

local instance coefficientRowsLocalRowkeeps (k:ℕ) : Decidable (rowKeeps k):=by unfold rowKeeps;infer_instance
local instance coefficientRowsLocalSweepregs (c k:ℕ) : Decidable (sweepRegs c k):=by unfold sweepRegs;infer_instance
def coefficientRows:=code 187516 187515 187518 (physicalRow .coeff)
theorem widen_coefficients (a:MachineState)(pc:a.pc=0)(n m:ℕ)(size:a.indices 187500=m)(cap:a.indices 187515=n)
    (start:a.indices 187516=0)(unit:a.indices 187518=1)(room:a.indices 187510+2*(n*m)≤a.indices 187513):
    let B:=a.indices 187513
    let V:=packedValue (m+1) (expandedCoeff a.memory (a.indices 187510) m)
    ∃ t f,execute coefficientRows t a=some f ∧ Halted coefficientRows f ∧ t≤n*(19*m+62)+1 ∧
      RowFrame (sweepRegs 187516) realKeeps a f ∧ WordBlock a.memory f.memory B (n*(m+1)) V:=by
  intro B V
  apply programmed_rows .coeff 187516 187515 187518 n m B V a pc start cap unit
    (by decide) (by decide) (by decide) size (by decide)
  intro i b hi cursor frame prev
  have w:b.indices 187500=m:=(frame.ix _ (by decide)).trans size
  have src:b.indices 187510=a.indices 187510:=frame.ix _ (by decide)
  have dst:b.indices 187513=B:=frame.ix _ (by decide)
  have source:rowSource .coeff b=a.indices 187510+2*(i*m):=by simp [rowSource,inputOffset,originalPort,src,w,cursor]
  have out:rowOutput .coeff b=B+2*(i*(m+1)):=by simp [rowOutput,outputOffset,expandedPort,dst,w,cursor]
  have within:=last_row_within (m:=m) hi
  have safe:a.indices 187510+2*(i*m)+2*m≤B:=by dsimp [B];omega
  refine ⟨Or.inr (by rw [source,out];simp [copyCount];omega),out,?_⟩
  intro k hk;change _=packedValue (m+1) _ (i*(m+1)+k)
  rw [packed_at _ _ _ hk]
  cases k with
  | zero => rfl
  | succ j =>
    have jlt:j<m:=by omega
    simp only [physicalRowValue,copyCount,reduceCtorEq,ite_false,w,if_pos jlt,source,expandedCoeff]
    rw [read_shift]
    exact read_before (fun x hx=>prev.away x (Or.inl hx)) (by omega)
end NLARootBatch.MomentEmbed
end
