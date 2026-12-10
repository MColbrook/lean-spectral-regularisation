module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAxisIdentityWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetFullBlockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation
def axisBlock(out width atlas D:ℕ)(row col:Axis):Block:=
  ⟨out,width,row.offset,col.offset,row.count,col.count,row.active,col.active,row.first,col.first,row.level,col.level,atlas,D⟩
theorem physical_axis_block(side:Bool)(a:MachineState):
    blockAt side a=axisBlock (a.indices 193140) (a.indices 193141) (a.indices (NLARootBatch.MomentGeometry.atlasBasePort side))
      (a.indices (NLARootBatch.MomentGeometry.atlasStridePort side)) (axisAt false a) (axisAt true a):=rfl
theorem AxisEquivalent.block_value {row col R C:Axis}(r:AxisEquivalent row R)(c:AxisEquivalent col C)
    (out width atlas dim:ℕ)(mem:ℕ→ℝ)(i j:ℕ):
    (axisBlock out width atlas dim row col).entry mem i j=(axisBlock out width atlas dim R C).entry mem i j:=by
  by_cases hit:i<row.active ∧ j<col.active
  · have ri:=r.first (Nat.zero_lt_of_lt hit.1);have cj:=c.first (Nat.zero_lt_of_lt hit.2)
    simp only [axisBlock,Block.entry,Block.source,r.active,c.active,r.level,c.level,ri,cj]
  · have other:¬(i<R.active ∧ j<C.active):=by simpa only [←r.active,←c.active] using hit
    simp [axisBlock,Block.entry,hit,other]
theorem AxisEquivalent.block_live {row col R C:Axis}(r:AxisEquivalent row R)(c:AxisEquivalent col C)
    {out width atlas dim:ℕ}(live:(axisBlock out width atlas dim R C).Live):
    (axisBlock out width atlas dim row col).Live:=by
  obtain ⟨old,rows,cols,fit⟩:=live
  refine ⟨old,?_,?_,?_⟩
  · change R.active=0 ∨ R.first+R.active≤dim at rows
    change row.active=0 ∨ row.first+row.active≤dim
    by_cases zero:row.active=0
    · exact Or.inl zero
    · rw [r.first (Nat.pos_of_ne_zero zero),r.active];exact rows
  · change C.active=0 ∨ C.first+C.active≤dim at cols
    change col.active=0 ∨ col.first+col.active≤dim
    by_cases zero:col.active=0
    · exact Or.inl zero
    · rw [c.first (Nat.pos_of_ne_zero zero),c.active];exact cols
  · change col.offset+col.count≤width
    rw [c.offset,c.count];exact fit
theorem AxisEquivalent.block_address {row col R C:Axis}(r:AxisEquivalent row R)(c:AxisEquivalent col C)
    (out width atlas dim i j:ℕ):
    (axisBlock out width atlas dim row col).address i j=(axisBlock out width atlas dim R C).address i j:=by
  simp [axisBlock,Block.address,r.offset,c.offset]
end NLARootBatch.LocalTarget
end
