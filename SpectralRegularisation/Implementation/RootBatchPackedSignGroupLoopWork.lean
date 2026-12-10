module

public import SpectralRegularisation.Implementation.RootBatchPackedSignGroupInvariantWork

@[expose] public section

/-! A fixed outer loop decodes all rows of a preprocessed radix group.
The bound charges every loop comparison and return jump. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

def finish := 1+rowCode.length
def header : Program := [.indexBranchLT 131022 131011 1 finish]
def groupCode := embedProgram header rowCode [.halt] (.indexBranchLT 0 0 0 0)

theorem group_halted (s : MachineState) : Halted groupCode {s with pc:=finish} := by
  have length : (header++rowCode.map (relocateInstruction header.length (.indexBranchLT 0 0 0 0))).length=finish:=by
    simp [header,finish];omega
  have h:=instruction_at_prefix (header++rowCode.map (relocateInstruction header.length (.indexBranchLT 0 0 0 0))) [] .halt
  rw [length] at h
  simpa only [Halted,groupCode,embedProgram,List.append_assoc] using h

theorem group_iteration {s f : MachineState} {t : ℕ} (go : s.indices 131022<s.indices 131011)
    (ex : execute rowCode t {s with pc:=0}=some f) (stop : Halted rowCode f) :
    execute groupCode (1+t+1) {s with pc:=0}=some {f with pc:=0} := by
  have start : execute groupCode 1 {s with pc:=0}=some {s with pc:=1}:=by
    simp [execute,step,groupCode,header,embedProgram,go]
  have e:=embedProgram_execute header rowCode [.halt] (.indexBranchLT 0 0 0 0) t {s with pc:=0} f ex
  have h:=embedProgram_halt_target header rowCode [.halt] (.indexBranchLT 0 0 0 0) f stop
  change execute groupCode t {s with pc:=1}=some (relocateState 1 f) at e
  change groupCode[1+f.pc]?=some (.indexBranchLT 0 0 0 0) at h
  rw [execute_add,execute_add,start,Option.bind_some,e,Option.bind_some]
  simp [execute,step,relocateState,h]

theorem group_loop (g : Group) (mem : ℕ→ℝ) (j : ℕ) (s : MachineState) (h : Cursor g mem j s)
    (cap : j≤g.rows) (apart : g.biasBase+g.rows≤g.output) (dg : ∀ i<g.rows,g.digit i<2^g.bits) :
    ∃ t f,execute groupCode t {s with pc:=0}=some f ∧ Halted groupCode f ∧ t≤j*(7*g.bits+27)+1 ∧
      Cursor g mem 0 f := by
  induction j generalizing s with
  | zero =>
    have off : ¬s.indices 131022<s.indices 131011:=by rw [h.zero,h.remaining];omega
    refine ⟨1,{s with pc:=finish},?_,group_halted s,by omega,?_⟩
    · simp [execute,step,groupCode,header,embedProgram,off]
    · exact {h with}
  | succ j ih =>
    let a:={s with pc:=0}
    have pos : 0<base g:=by unfold base;positivity
    have rb : a.registers 131015≠0:=h.radix.trans_ne pos.ne'
    have pl : place a≠0:=by
      change s.registers 131016/s.registers 131015≠0
      rw [h.width,h.radix];positivity
    obtain ⟨t,f,ex,hf,ct,out⟩:=physical_row a rfl rb pl
    have hx : Cursor g mem (j+1) a:={h with}
    have next:=cursor_step hx (by omega) apart dg out
    have begin:=group_iteration (s:=s) (by rw [h.zero,h.remaining];omega) ex hf
    obtain ⟨u,last,eu,hu,cu,done⟩:=ih f next (by omega)
    refine ⟨1+t+1+u,last,?_,hu,?_,done⟩
    · rw [execute_add,begin,Option.bind_some];exact eu
    · have cost : t≤7*g.bits+25:=by simpa only [a,h.bits] using ct
      rw [Nat.succ_mul]
      omega

end NLARootBatch.Packed
end
