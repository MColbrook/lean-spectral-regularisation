module

public import SpectralRegularisation.Implementation.RootBatchReferenceHighSizeStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLANaturalIndexCode
open scoped BigOperators

def highContribution {G:ℕ} (width bits:Fin G→ℕ) (τ j:ℕ):ℕ:=
  if ok:j<G then (if τ<bits ⟨j,ok⟩ then width ⟨j,ok⟩ else 0) else 0
def highPartial {G:ℕ} (width bits:Fin G→ℕ) (τ k:ℕ):ℕ:=
  ∑ j∈Finset.range k,highContribution width bits τ j
def highIndexChanges:List ℕ:=[181220,183048,185154,185155,185156]
def HighScanState {G:ℕ} (w b:Fin G→ℕ) (τ:ℕ) (a:MachineState) (k:ℕ) (s:MachineState):Prop:=
  s.registers 185150=(highPartial w b τ k:ℝ) ∧ s.memory=a.memory ∧
  (∀ j,j∉highIndexChanges → s.indices j=a.indices j) ∧
  ∀ j,j<185150 ∨ 185153<j → s.registers j=a.registers j

theorem high_scan_body {G:ℕ} (w b:Fin G→ℕ) (τ:ℕ) (a:MachineState)
    (tau:a.indices 185151=τ)
    (rows:∀ g:Fin G,a.memory (a.indices 180013+5*g.val+1)=(w g:ℝ) ∧
      a.memory (a.indices 180013+5*g.val+2)=(b g:ℝ)):
    StepContract highSizeStep G (HighScanState w b τ a) (fun _=>11):=by
  intro j more s atJ state
  obtain ⟨acc,mem,ix,rx⟩:=state
  let g:Fin G:=⟨j,more⟩
  have dir:=ix 180013 (by decide)
  have ww:s.memory (s.indices 180013+5*s.indices 181220+1)=(w g:ℝ):=by rw [mem,dir,atJ.number];exact (rows g).1
  have bb:s.memory (s.indices 180013+5*s.indices 181220+2)=(b g:ℝ):=by rw [mem,dir,atJ.number];exact (rows g).2
  obtain ⟨f,run,halt,mm,value,indices,reals⟩:=high_size_step s atJ.pc (w g) (b g) τ ww bb ((ix _ (by decide)).trans tau)
  refine ⟨_,f,run,halt,(indices _ (by decide)).trans atJ.number,(indices _ (by decide)).trans atJ.count,
    (indices _ (by decide)).trans atJ.one,?_,le_rfl⟩
  refine ⟨?_,mm.trans mem,?_,?_⟩
  · change f.registers 185150=_
    rw [value,acc];simp [highPartial,Finset.sum_range_succ,highContribution,more,g]
  · intro k outside
    have hc:k≠181220:=by intro eq;subst k;exact outside (by decide)
    have ho:k∉[185154,185155,185156]:=by
      simp [highIndexChanges] at outside;simp [*]
    exact (after_group_index_frame f k hc).trans ((indices k ho).trans (ix k outside))
  · intro k out;exact (reals k out).trans (rx k out)

def zeroHighCount:Program:=[.literal 185150 0 1,.halt]
def highZeroed (a:MachineState):MachineState:={a with pc:=1,registers:=Function.update a.registers 185150 0}
theorem zero_high_count (a:MachineState) (pc:a.pc=0):
    execute zeroHighCount 1 a=some (highZeroed a) ∧ Halted zeroHighCount (highZeroed a):=by
  constructor
  · simp [zeroHighCount,highZeroed,pc,execute,step]
  · rfl

def highRealScan:=sequenceProgram zeroHighCount (countedGroups highSizeStep)

theorem scan_high_sizes {G:ℕ} (w b:Fin G→ℕ) (τ:ℕ) (a:MachineState) (pc:a.pc=0)
    (count:a.indices 180012=G) (tau:a.indices 185151=τ)
    (rows:∀ g:Fin G,a.memory (a.indices 180013+5*g.val+1)=(w g:ℝ) ∧
      a.memory (a.indices 180013+5*g.val+2)=(b g:ℝ)):
    ∃ t f,execute highRealScan t a=some f ∧ Halted highRealScan f ∧ t≤13*G+6 ∧
      f.registers 185150=(highPartial w b τ G:ℝ) ∧ f.memory=a.memory ∧
      (∀ k,k∉highIndexChanges → f.indices k=a.indices k) ∧
      ∀ k,k<185150 ∨ 185153<k → f.registers k=a.registers k:=by
  obtain ⟨zero,hz⟩:=zero_high_count a pc
  let c:={highZeroed a with pc:=0}
  have ini:HighScanState w b τ a 0 (groupStart c):=by
    refine ⟨?_,run_memory groupSetup c,?_,?_⟩
    · simp [groupStart,c,highZeroed,run_reals,highPartial]
    · intro k out
      have h1:k≠181220:=by intro eq;subst k;exact out (by decide)
      have h2:k≠183048:=by intro eq;subst k;exact out (by decide)
      simp [groupStart,groupSetup,c,highZeroed,run,applyAssignment,destination,value,Function.update_apply,h1,h2]
    · intro k out
      simp [groupStart,c,highZeroed,run_reals,Function.update_apply,show k≠185150 by omega]
  obtain ⟨times,last,len,history,atEnd,data,run,halt,price⟩:=execute_counted_groups _ G _ _
    (high_scan_body w b τ a tau rows) c rfl count ini
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ zero hz run,halted_sequence _ _ _ halt,?_,data⟩
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at price
  omega
end NLARootBatch.MomentGeometry
end
