module

public import SpectralRegularisation.Implementation.RootBatchPackedSignDyadicRAMWork

@[expose] public section

/-! A charged binary-search mesh quantizer for one signed real component.
Integer floor appears only in the proof identifying the returned cell. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def quantHead : Program := [.indexLiteral 131020 0 1,.indexAdd 0 131012 131020 2,
  .mul 131032 131028 131027 3,.add 0 131026 131032 4,.mul 1 131029 131027 5,.halt]
def quantTail : Program := [.div 131030 2 131027 1,.sub 131030 131030 131028 2,
  .mul 131031 131030 131027 3,.halt]
def quant := sequenceProgram quantHead (sequenceProgram dyadicProgram quantTail)
def quantSetup (s : MachineState) : MachineState :=
  let shift:=s.registers 131028*s.registers 131027
  {s with
    pc := 5
    indices := Function.update (Function.update s.indices 131020 0) 0 (s.indices 131012)
    registers := Function.update (Function.update (Function.update s.registers 131032 shift) 0
      (s.registers 131026+shift)) 1 (s.registers 131029*s.registers 131027)}
def quantOut (s : MachineState) : MachineState :=
  let d:=s.registers 2/s.registers 131027-s.registers 131028
  {s with
    pc := 3
    registers := Function.update (Function.update (Function.update s.registers 131030
      (s.registers 2/s.registers 131027)) 131030 d) 131031 (d*s.registers 131027)}

theorem quant_cell (bits : ℕ) (x e : ℝ) (ep : 0<e) (xp : 0≤x) (upper : x<(2:ℝ)^bits*e) :
    ∃ d : ℕ,d<2^bits ∧ (d:ℝ)*e≤x ∧ x<((d:ℝ)+1)*e ∧
      dyadicSelect bits x ((2:ℝ)^bits*e)=(d:ℝ)*e := by
  let d:=⌊x/e⌋₊
  have pos : 0≤x/e:=div_nonneg xp ep.le
  have lo : (d:ℝ)≤x/e:=Nat.floor_le pos
  have hi : x/e<(d:ℝ)+1:=Nat.lt_floor_add_one _
  have small : (d:ℝ)<(2:ℝ)^bits:=lo.trans_lt ((div_lt_iff₀ ep).2 upper)
  have dn : d<2^bits:=by exact_mod_cast small
  have low:=(le_div_iff₀ ep).1 lo
  have high:=(div_lt_iff₀ ep).1 hi
  exact ⟨d,dn,low,high,dyadicSelect_correct bits d x e ep dn low high⟩

theorem quant_component (s : MachineState) (pc : s.pc=0) (bits H : ℕ) (x e : ℝ)
    (kb : s.indices 131012=bits) (input : s.registers 131026=x) (mesh : s.registers 131027=e)
    (shift : s.registers 131028=(H:ℝ)) (radix : s.registers 131029=(2:ℝ)^bits) (ep : 0<e)
    (low : 0≤x+H*e) (high : x+H*e<(2:ℝ)^bits*e) :
    ∃ (d : ℤ) (t : ℕ) (f : MachineState),execute quant t s=some f ∧ Halted quant f ∧ t≤7*bits+15 ∧
      f.registers 131030=(d:ℝ) ∧ f.registers 131031=(d:ℝ)*e ∧
      -((H:ℕ):ℤ)≤d ∧ d<(2^bits:ℕ)-((H:ℕ):ℤ) ∧ (d:ℝ)*e≤x ∧ x<(d:ℝ)*e+e ∧ f.memory=s.memory ∧
      (∀ i,3 ≤ i → i≠131020 → f.indices i=s.indices i) ∧
      (∀ i,5 ≤ i → (i<131030 ∨ 131033 ≤ i) → f.registers i=s.registers i) := by
  obtain ⟨d,db,dl,du,chosen⟩:=quant_cell bits (x+H*e) e ep low high
  have head : execute quantHead 5 s=some (quantSetup s) := by simp [execute,step,quantHead,quantSetup,pc]
  have hh : Halted quantHead (quantSetup s) := rfl
  let a:={quantSetup s with pc:=0}
  obtain ⟨t,z,ex,hz,val,tc,fr⟩:=select_in_ram a rfl
  let w:={z with pc:=0}
  have ii (i : ℕ) (lo : 3 ≤ i) (away : i≠131020) : w.indices i=s.indices i := by
    simpa [w,a,quantSetup,show i≠0 by omega,away] using fr.indices i lo
  have rr (i : ℕ) (lo : 5 ≤ i) (away : i≠131032) : w.registers i=s.registers i := by
    simpa [w,a,quantSetup,show i≠0 by omega,show i≠1 by omega,away] using fr.registers i lo
  have pick : w.registers 2=(d:ℝ)*e:=by simpa [w,a,quantSetup,kb,input,mesh,shift,radix,chosen] using val
  have hmesh : w.registers 131027=e:=(rr 131027 (by decide) (by decide)).trans mesh
  have hshift : w.registers 131028=(H:ℝ):=(rr 131028 (by decide) (by decide)).trans shift
  have raw : w.registers 2/w.registers 131027-w.registers 131028=((d:ℤ)-(H:ℤ):ℝ):=by
    simp [pick,hmesh,hshift,ep.ne']
  have endRun : execute quantTail 3 w=some (quantOut w) := by
    have nonzero : w.registers 131027≠0:=hmesh.trans_ne ep.ne'
    simp [execute,step,quantTail,quantOut,w,nonzero]
  have halt : Halted quantTail (quantOut w) := rfl
  have run:=execute_sequence dyadicProgram quantTail a z (quantOut w) t 3 ex hz endRun
  have st:=halted_sequence dyadicProgram quantTail _ halt
  have all:=execute_sequence quantHead (sequenceProgram dyadicProgram quantTail) s (quantSetup s) _ 5 (t+1+3) head hh run
  have stop:=halted_sequence quantHead (sequenceProgram dyadicProgram quantTail) _ st
  refine ⟨(d:ℤ)-H,_,_,all,stop,?_,?_,?_,by omega,by omega,?_,?_,fr.memory,?_,?_⟩
  · have cost : t≤7*bits+5:=by simpa only [a,quantSetup,Function.update_self,kb] using tc
    omega
  · change (quantOut w).registers 131030=_
    simpa [quantOut] using raw
  · change (quantOut w).registers 131031=_
    simp [quantOut,pick,hmesh,hshift,ep.ne']
  · push_cast;linarith
  · push_cast;linarith
  · exact ii
  · intro i lo bound
    change (quantOut w).registers i=_
    simp [quantOut,show i≠131030 by omega,show i≠131031 by omega,rr i lo (by omega)]

end NLARootBatch.Packed
end
