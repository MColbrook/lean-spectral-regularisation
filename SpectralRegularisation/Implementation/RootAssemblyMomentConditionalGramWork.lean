module

public import SpectralRegularisation.Implementation.RootAssemblyMomentPublishOccupiedWindowWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialOccupiedBranchWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.Packed
open scoped Matrix.Norms.L2Operator
def conditionalGram (side:Bool):=spatialBranch (buildWindowGram side)
noncomputable def conditionalClock {k:ℕ}(b:ℕ)(x:Fin k→ℂ)(h:ℕ)(j:Fin k):ℕ:=by
  classical
  exact if FirstCellRank x h j then 2+buildWindowCost k b (canonicalRows x h j) (canonicalCols x h j) else 1
noncomputable def conditionalSpace {k:ℕ}(x:Fin k→ℂ)(h:ℕ)(j:Fin k):ℕ:=by
  classical
  exact if FirstCellRank x h j then spatialCellSpace k (canonicalRows x h j) (canonicalCols x h j) else 0

theorem run_conditional_gram (side:Bool){n d p floor h start:ℕ}(x:Fin (n-d)→ℂ)(j:Fin (n-d))(a:MachineState)(pc:a.pc=0)
    (norm:∀i,‖x i‖≤2)(ready:WindowReady x h start (sortedRankCell x h j) a)
    (flag:a.indices 190510=1 ↔ FirstCellRank x h j)(binary:a.indices 190510=0 ∨ a.indices 190510=1)
    (zero:a.indices 190528=0)(rank:a.indices 190521=j.val)
    (R:ℕ→ℕ→ℂ)(bank:IntegerGramBank n d p R (a.indices (mantissaPort side)) a)
    (stride:a.indices 187462=n-d)(n2:2≤n)(bits:a.indices 187463=momentPackingBits n p)
    (shift:a.registers 187465=(groupMantissa (momentPackingBits n p):ℝ))(radix:a.registers 187466=((2^(26*momentPackingBits n p):ℕ):ℝ))
    (slot:recordOf side a+12≤floor)(arena:floor≤a.indices 31):
    ∃t f,execute (conditionalGram side) t a=some f ∧ Halted (conditionalGram side) f ∧
      t≤conditionalClock (momentPackingBits n p) x h j ∧
      (FirstCellRank x h j → Nonempty (PublishedWindow p floor (recordOf side a) (f.indices 31) x h j R f.memory)) ∧
      f.indices 31=a.indices 31+conditionalSpace x h j ∧
      (∀z,z<a.indices 31 → z<recordOf side a ∨ recordOf side a+12≤z → f.memory z=a.memory z) ∧
      f.indices 190521=j.val ∧ (∀i∈sweepInts,f.indices i=a.indices i) ∧ ∀i∈sweepReals,f.registers i=a.registers i:=by
  classical
  by_cases first:FirstCellRank x h j
  · obtain ⟨t,f,go,hh,paid,field,top,old,next,ix,rr⟩:=
      publish_occupied_window side x j a pc norm ready first rank R bank stride n2 bits shift radix slot arena
    obtain ⟨ex,halt⟩:=spatial_branch_true (buildWindowGram side) a f t pc (flag.mpr first) zero go hh
    exact ⟨_,_,ex,halt,by simp only [conditionalClock,if_pos first];omega,fun _=>field,
      by simpa only [conditionalSpace,if_pos first] using top,old,next,ix,rr⟩
  · have off:a.indices 190510=0:=binary.resolve_right (fun on=>first (flag.mp on))
    obtain ⟨ex,halt⟩:=spatial_branch_false (buildWindowGram side) a pc off
    exact ⟨_,_,ex,halt,by simp [conditionalClock,first],fun ok=>False.elim (first ok),
      by simp [conditionalSpace,first],fun _ _ _=>rfl,rank,fun _ _=>rfl,fun _ _=>rfl⟩
end NLARootBatch.MomentConstruction
end
