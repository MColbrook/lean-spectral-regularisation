module

public import SpectralRegularisation.Implementation.RootAssemblyMomentProductSweepDataWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentStartObservedSpatialScanWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
def routeProductSize:List Assignment:=[.literal 190345 0,.literal 190521 0,.add 191111 192302 190521]
def restartProductLevels:=sequenceProgram (program routeProductSize) resetLevelPower
def reserveProductGrid:=sequenceProgram restartProductLevels (program allocateProductSlab)
theorem restart_product_levels (a:MachineState)(pc:a.pc=0):
    ∃f,execute restartProductLevels 5 a=some f ∧ Halted restartProductLevels f ∧
      f.indices 190345=0 ∧ f.indices 190521=0 ∧ f.indices 191111=a.indices 192302 ∧ f.registers 190368=1 ∧
      f.memory=a.memory ∧ (∀i,i∉[190345,190521,191111] → f.indices i=a.indices i) ∧ ∀i,i≠190368 → f.registers i=a.registers i:=by
  let c:=run routeProductSize a
  let u:MachineState:={c with pc:=1,registers:=Function.update c.registers 190368 1}
  obtain ⟨ex,hh,_⟩:=program_correct routeProductSize a pc
  have re:execute resetLevelPower 1 {c with pc:=0}=some u:=by simp [resetLevelPower,execute,step,u]
  have rh:Halted resetLevelPower u:=rfl
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ ex hh re,halted_sequence _ _ _ rh,?_,?_,?_,?_,run_memory _ _,?_,?_⟩
  · change (run routeProductSize a).indices 190345=0;simp [routeProductSize,run,applyAssignment,destination,value]
  · change (run routeProductSize a).indices 190521=0;simp [routeProductSize,run,applyAssignment,destination,value]
  · change (run routeProductSize a).indices 191111=_;simp [routeProductSize,run,applyAssignment,destination,value]
  · change (Function.update c.registers (190368:ℕ) (1:ℝ)) 190368=1;simp
  · intro i hi;change (run routeProductSize a).indices i=a.indices i;apply run_index_outside
    intro v mem eq;have h:i∉routeProductSize.map destination:=by simp [routeProductSize,destination] at hi ⊢;omega
    exact h (List.mem_map.mpr ⟨v,mem,eq.symm⟩)
  · intro i ne;change (Function.update c.registers (190368:ℕ) (1:ℝ)) i=a.registers i
    rw [Function.update_of_ne ne];exact congrFun (run_reals _ _) i

theorem reserve_product_grid (a:MachineState)(pc:a.pc=0)(k q levels feat:ℕ)
    (kval:a.indices 190522=k)(count:a.indices 190524=levels)(qval:a.indices 192302=q)(Fval:a.indices 192300=feat)
    (fit:feat+2*((levels*k)*k*q)≤a.indices 31):
    ∃f,execute reserveProductGrid 20 a=some f ∧ Halted reserveProductGrid f ∧
      ProductLayout (a.indices 31) feat k q levels f ∧ f.indices 31=a.indices 31 ∧ f.memory=a.memory ∧
      f.indices 190345=0 ∧ f.indices 190521=0 ∧ f.indices 190522=k ∧ f.indices 190524=levels ∧ f.registers 190368=1 ∧
      (∀i,i∉[190345,190521,191111] → i∉allocateProductSlab.map destination → f.indices i=a.indices i) ∧
      ∀i,i≠190368 → f.registers i=a.registers i:=by
  obtain ⟨g,ex,hg,lev,rank,cols,one,mem,ix,rr⟩:=restart_product_levels a pc
  let g0:MachineState:={g with pc:=0}
  obtain ⟨runp,hp,startb,stride,_,dim,width,_,endp,front,mem2,rr2,ix2⟩:=allocate_product_slab g0 rfl k q levels
    ((ix _ (by decide)).trans kval) (cols.trans qval) ((ix _ (by decide)).trans count)
  let f:=relocateState restartProductLevels.length (run allocateProductSlab g0)
  have same:g0.indices 31=a.indices 31:=ix _ (by decide)
  refine ⟨f,execute_sequence _ _ _ _ _ _ _ ex hg runp,halted_sequence _ _ _ hp,?_,front.trans same,
    mem2.trans mem,(ix2 _ (by decide)).trans lev,(ix2 _ (by decide)).trans rank,
    (ix2 _ (by decide)).trans ((ix _ (by decide)).trans kval),(ix2 _ (by decide)).trans ((ix _ (by decide)).trans count),
    (congrFun rr2 _).trans one,fun i i1 i2=>(ix2 i i2).trans (ix i i1),fun i ne=>(congrFun rr2 i).trans (rr i ne)⟩
  refine ⟨startb.trans same,stride,dim,width,(ix2 _ (by decide)).trans ((ix _ (by decide)).trans Fval),
    (ix2 _ (by decide)).trans ((ix _ (by decide)).trans qval),endp.trans (congrArg (fun z=>productSlabEnd z k q levels) same),fit⟩
end NLARootBatch.MomentConstruction
end
