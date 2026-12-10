module

public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalCellCenterWork
public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalAcceptanceWork
public import SpectralRegularisation.Implementation.RootBatchReferenceLocalCellAcceptanceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def routeAcceptance:Program:=[.copy 190310 190410 1,.copy 190311 190411 2,.copy 190312 190412 3,
  .copy 190313 190413 4,.copy 190314 190414 5,.halt]
def routedAcceptance (a:MachineState):MachineState:=
  let r:=Function.update (Function.update (Function.update a.registers 190310 (a.registers 190410)) 190311 (a.registers 190411)) 190312 (a.registers 190412)
  {a with pc:=5,registers:=Function.update (Function.update r 190313 (a.registers 190413)) 190314 (a.registers 190414)}
def testCellKey:=sequenceProgram centerFromCellKeys (sequenceProgram routeAcceptance acceptProgram)
theorem test_cell_key (a:MachineState) (pc:a.pc=0) (I:GridKey) (h:ℕ) (z:ℂ) (atPoint:pointAt a=z)
    (radix:a.registers 190368=(2:ℝ)^h) (x:a.registers 190440=(I.1:ℝ)) (y:a.registers 190441=(I.2:ℝ)):
    ∃ f,execute testCellKey 27 a=some f ∧ Halted testCellKey f ∧
      f.indices 190310=(if 8*cellWidth h<‖z-cellCenter (cellWidth h) I‖ then 1 else 0) ∧
      f.memory=a.memory ∧ (∀ k,k≠190310 → f.indices k=a.indices k) ∧
      ∀ k,(k<190310 ∨ 190319<k) → k∉[190412,190413,190414,190442] → f.registers k=a.registers k:=by
  classical
  obtain ⟨b,center,hb,c,w,m,ix,rx⟩:=center_from_cell_keys a pc I h radix x y
  let s:={b with pc:=0}
  have run:execute routeAcceptance 5 s=some (routedAcceptance s):=by simp [s,execute,step,routeAcceptance,routedAcceptance,Function.update_apply]
  have stop:Halted routeAcceptance (routedAcceptance s):=rfl
  let e:={routedAcceptance s with pc:=0}
  have zr:e.registers 190310=z.re:=by
    change b.registers 190410=z.re
    exact (rx _ (by decide)).trans (congrArg Complex.re atPoint)
  have zi:e.registers 190311=z.im:=by
    change b.registers 190411=z.im
    exact (rx _ (by decide)).trans (congrArg Complex.im atPoint)
  have er:e.registers 190312=(cellCenter (cellWidth h) I).re:=congrArg Complex.re c
  have ei:e.registers 190313=(cellCenter (cellWidth h) I).im:=congrArg Complex.im c
  have wd:e.registers 190314=cellWidth h:=w
  obtain ⟨f,ex,hf,flag,mm,indices,regs⟩:=physical_cell_acceptance e rfl z (cellCenter (cellWidth h) I) (cellWidth h) (cell_width_positive _) zr zi er ei wd
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ center hb (execute_sequence _ _ _ _ _ _ _ run stop ex),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),flag,mm.trans m,?_,?_⟩
  · intro k good;exact (indices k good).trans (congrFun ix k)
  · intro k out good;apply (regs k (by omega)).trans
    change (routedAcceptance s).registers k=a.registers k
    have h310:k≠190310:=by omega
    have h311:k≠190311:=by omega
    have h312:k≠190312:=by omega
    have h313:k≠190313:=by omega
    have h314:k≠190314:=by omega
    simpa [routedAcceptance,s,Function.update_apply,h310,h311,h312,h313,h314] using rx k good
end NLARootBatch.MomentGeometry
end
