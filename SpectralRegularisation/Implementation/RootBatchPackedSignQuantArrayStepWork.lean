module

public import SpectralRegularisation.Implementation.RootBatchPackedSignUniqueQuantizationWork
public import SpectralRegularisation.Implementation.RootBatchPackedSignScanControlWork

@[expose] public section

/-! Read an actual strided real entry, quantize it and store its signed
integer into a contiguous matrix rectangle. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.Packed.QuantArray
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def atWord (s : MachineState) (j : ℕ) := s.memory (s.indices 131071+j*s.indices 131072)
def readCode : Program := [.indexMul 131075 131074 131072 1,.indexAdd 131075 131071 131075 2,.read 131026 131075 3,.halt]
def readState (s : MachineState) : MachineState :=
  {s with
    pc := 3
    indices := Function.update (Function.update s.indices 131075 (s.indices 131074*s.indices 131072)) 131075
      (s.indices 131071+s.indices 131074*s.indices 131072)
    registers := Function.update s.registers 131026 (atWord s (s.indices 131074))}
def putCode : Program := [.indexAdd 131077 131073 131074 1,.write 131077 131030 2,
 .indexLiteral 131076 1 3,.indexAdd 131074 131074 131076 4,.halt]
def putState (s : MachineState) : MachineState :=
  {s with
    pc := 4
    indices := Function.update (Function.update (Function.update s.indices 131077 (s.indices 131073+s.indices 131074))
      131076 1) 131074 (s.indices 131074+1)
    memory := Function.update s.memory (s.indices 131073+s.indices 131074) (s.registers 131030)}
def wordCode := sequenceProgram readCode (sequenceProgram quant putCode)

theorem one (s : MachineState) (pc : s.pc=0) (bits H : ℕ) (e : ℝ)
    (kb : s.indices 131012=bits) (mesh : s.registers 131027=e) (shift : s.registers 131028=(H:ℝ))
    (radix : s.registers 131029=(2:ℝ)^bits) (ep : 0<e) (db : 2*H<2^bits)
    (inside : -(H:ℝ)*e≤atWord s (s.indices 131074) ∧ atWord s (s.indices 131074)≤(H:ℝ)*e) :
    ∃ t f,execute wordCode t s=some f ∧ Halted wordCode f ∧ t≤7*bits+24 ∧
      f.indices 131074=s.indices 131074+1 ∧ f.memory=Function.update s.memory (s.indices 131073+s.indices 131074)
        (meshInt (atWord s (s.indices 131074)) e:ℝ) ∧
      (∀ i,3 ≤ i → i≠131020 → (i<131074 ∨ 131078 ≤ i) → f.indices i=s.indices i) ∧
      (∀ i,5 ≤ i → i≠131026 → (i<131030 ∨ 131033 ≤ i) → f.registers i=s.registers i) := by
  let a:={readState s with pc:=0}
  have start : execute readCode 3 s=some (readState s):=by simp [execute,step,readCode,readState,atWord,pc]
  have sh : Halted readCode (readState s):=rfl
  obtain ⟨t,z,ex,hz,c,val,_,_,_,_,mem,ix,reg⟩:=signed_mesh_component a rfl bits H (atWord s (s.indices 131074)) e
    (by simpa [a,readState] using kb) (by simp [a,readState]) (by simpa [a,readState] using mesh)
    (by simpa [a,readState] using shift) (by simpa [a,readState] using radix) ep db inside
  let w:={z with pc:=0}
  have ii (i : ℕ) (lo : 3 ≤ i) (ne : i≠131020) (away : i≠131075) : w.indices i=s.indices i:=by
    simpa [w,a,readState,away] using ix i lo ne
  have ptr:=ii 131073 (by decide) (by decide) (by decide)
  have j:=ii 131074 (by decide) (by decide) (by decide)
  have last : execute putCode 4 w=some (putState w):=by simp [execute,step,putCode,putState,w]
  have lh : Halted putCode (putState w):=rfl
  have sub:=execute_sequence quant putCode a z (putState w) t 4 ex hz last
  have hh:=halted_sequence quant putCode (putState w) lh
  have all:=execute_sequence readCode (sequenceProgram quant putCode) s (readState s) _ 3 (t+1+4) start sh sub
  have done:=halted_sequence readCode (sequenceProgram quant putCode) _ hh
  refine ⟨_,_,all,done,by omega,?_,?_,?_,?_⟩
  · change (putState w).indices 131074=_
    simp [putState,j]
  · change (putState w).memory=_
    have source : w.memory=s.memory:=mem
    simp only [putState,ptr,j,source]
    exact congrArg (Function.update s.memory (s.indices 131073+s.indices 131074)) val
  · intro i lo ne gap
    change (putState w).indices i=_
    simp [putState,show i≠131074 by omega,show i≠131076 by omega,show i≠131077 by omega,ii i lo ne (by omega)]
  · intro i lo ne gap
    change z.registers i=_
    simpa [a,readState,ne] using reg i lo gap

end NLARootBatch.Packed.QuantArray
end
