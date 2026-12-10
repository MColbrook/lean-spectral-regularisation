module

public import SpectralRegularisation.Implementation.RootBatchReferenceGeometricSeriesWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCellFeaturesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1700000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation
def pointAt (s:MachineState):ℂ:=⟨s.registers 190410,s.registers 190411⟩
def cellCenterAt (s:MachineState):ℂ:=⟨s.registers 190412,s.registers 190413⟩
def prepareSourceRatio:Program:=[
  .sub 190403 190410 190412 1,.sub 190404 190411 190413 2,.div 190403 190403 190414 3,
  .div 190404 190404 190414 4,.halt]
def sourceRatioState (s:MachineState):MachineState:=
  let a:=pointAt s-cellCenterAt s
  let w:=s.registers 190414
  let r:=Function.update (Function.update s.registers 190403 a.re) 190404 a.im
  {s with pc:=4,registers:=Function.update (Function.update r 190403 (a.re/w)) 190404 (a.im/w)}
theorem prepare_source_ratio (s:MachineState) (pc:s.pc=0) (width:s.registers 190414≠0):
    ∃ f,execute prepareSourceRatio 4 s=some f ∧ Halted prepareSourceRatio f ∧
      ratioAt f=(pointAt s-cellCenterAt s)/(s.registers 190414:ℂ) ∧ termAt f=termAt s ∧
      f.indices=s.indices ∧ f.memory=s.memory ∧ ∀ i,i≠190403 → i≠190404 → f.registers i=s.registers i:=by
  refine ⟨sourceRatioState s,?_,rfl,?_,?_,rfl,rfl,?_⟩
  · simp [execute,step,prepareSourceRatio,sourceRatioState,pc,pointAt,cellCenterAt,Function.update_apply,width]
  · apply Complex.ext <;> simp [ratioAt,sourceRatioState,Complex.div_ofReal_re,Complex.div_ofReal_im]
  · simp [termAt,sourceRatioState]
  · intro i hi hj;simp [sourceRatioState,hi,hj,Function.update_apply]

def prepareTargetRatio:Program:=[
  .sub 190415 190410 190412 1,.sub 190416 190411 190413 2,.mul 190417 190415 190415 3,
  .mul 190418 190416 190416 4,.add 190417 190417 190418 5,.mul 190418 190401 190415 6,
  .mul 190419 190402 190416 7,.add 190418 190418 190419 8,.mul 190419 190402 190415 9,
  .mul 190420 190401 190416 10,.sub 190419 190419 190420 11,.div 190401 190418 190417 12,
  .div 190402 190419 190417 13,.mul 190403 190414 190415 14,.mul 190404 190414 190416 15,
  .literal 190420 0 16,.sub 190404 190420 190404 17,.div 190403 190403 190417 18,.div 190404 190404 190417 19,.halt]
def targetRatioState (s:MachineState):MachineState:=
  let q:=pointAt s-cellCenterAt s
  let c:=termAt s
  let w:=s.registers 190414
  let a:=q.re
  let b:=q.im
  let v:=a*a+b*b
  let t0:=Function.update (Function.update s.registers 190415 a) 190416 b
  let t1:=Function.update (Function.update (Function.update t0 190417 (a*a)) 190418 (b*b)) 190417 v
  let t2:=Function.update (Function.update (Function.update t1 190418 (c.re*a)) 190419 (c.im*b)) 190418 (c.re*a+c.im*b)
  let t3:=Function.update (Function.update (Function.update t2 190419 (c.im*a)) 190420 (c.re*b)) 190419 (c.im*a-c.re*b)
  let t4:=Function.update (Function.update t3 190401 ((c.re*a+c.im*b)/v)) 190402 ((c.im*a-c.re*b)/v)
  let t5:=Function.update (Function.update (Function.update t4 190403 (w*a)) 190404 (w*b)) 190420 0
  let t6:=Function.update t5 190404 (0-w*b)
  {s with pc:=19,registers:=Function.update (Function.update t6 190403 ((w*a)/v)) 190404 ((0-w*b)/v)}
theorem prepare_target_ratio (s:MachineState) (pc:s.pc=0) (away:pointAt s≠cellCenterAt s):
    ∃ f,execute prepareTargetRatio 19 s=some f ∧ Halted prepareTargetRatio f ∧
      ratioAt f=(s.registers 190414:ℂ)/(pointAt s-cellCenterAt s) ∧
      termAt f=termAt s/(pointAt s-cellCenterAt s) ∧ f.indices=s.indices ∧ f.memory=s.memory ∧
      ∀ i,i∉[190401,190402,190403,190404,190415,190416,190417,190418,190419,190420] → f.registers i=s.registers i:=by
  have nz:(s.registers 190410-s.registers 190412)*(s.registers 190410-s.registers 190412)+
      (s.registers 190411-s.registers 190413)*(s.registers 190411-s.registers 190413)≠0:=by
    change Complex.normSq (pointAt s-cellCenterAt s)≠0
    exact (Complex.normSq_pos.mpr (sub_ne_zero.mpr away)).ne'
  refine ⟨targetRatioState s,?_,rfl,?_,?_,rfl,rfl,?_⟩
  · simp (config:={maxSteps:=1700000}) [execute,step,prepareTargetRatio,targetRatioState,pc,pointAt,cellCenterAt,termAt,Function.update_apply,nz]
  · apply Complex.ext <;> simp [ratioAt,targetRatioState,Complex.div_re,Complex.div_im,Complex.normSq_apply,div_eq_mul_inv] <;> ring
  · apply Complex.ext <;> simp [termAt,targetRatioState,Complex.div_re,Complex.div_im,Complex.normSq_apply,div_eq_mul_inv] <;> ring
  · intro i h;simp at h;simp [targetRatioState,Function.update_apply,h]
end NLARootBatch.MomentGeometry
end
