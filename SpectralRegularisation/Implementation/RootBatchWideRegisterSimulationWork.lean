module

public import SpectralRegularisation.Implementation.RootPrivateRegisterTraceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LaneGuard
open DeterministicSpectralRegularisation NLARootPrivateRegisters
/-- The instruction-by-instruction simulation of RootPrivateRegisterTraceWork
also applies above a larger caller-selected register threshold. -/
theorem step_wide (p : Program) (k : ℕ) (room:bound p≤k) (s ext : MachineState) :
    step p (overlay k ext s)=(step p s).map (overlay k ext) := by
  classical
  cases hf : p[s.pc]? with
  | none => simp [step,overlay,hf]
  | some inst =>
    have safe {j : ℕ} (h : j∈ports inst) : j<k := (port_lt (List.mem_of_getElem? hf) h).trans_le room
    cases inst with
    | literal d q j =>
      have hd : d<k:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_update _ _ hd]
    | copy d a j =>
      have hd : d<k:=safe (by simp [ports])
      have ha : a<k:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_low _ _ ha,merge_update _ _ hd]
    | add d a b j =>
      have hd : d<k:=safe (by simp [ports])
      have ha : a<k:=safe (by simp [ports])
      have hb : b<k:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_low _ _ ha,merge_low _ _ hb,merge_update _ _ hd]
    | sub d a b j =>
      have hd : d<k:=safe (by simp [ports])
      have ha : a<k:=safe (by simp [ports])
      have hb : b<k:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_low _ _ ha,merge_low _ _ hb,merge_update _ _ hd]
    | mul d a b j =>
      have hd : d<k:=safe (by simp [ports])
      have ha : a<k:=safe (by simp [ports])
      have hb : b<k:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_low _ _ ha,merge_low _ _ hb,merge_update _ _ hd]
    | div d a b j =>
      have hd : d<k:=safe (by simp [ports])
      have ha : a<k:=safe (by simp [ports])
      have hb : b<k:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_low _ _ ha,merge_low _ _ hb,merge_update _ _ hd]
      split <;> rfl
    | branchLT a b j z =>
      have ha : a<k:=safe (by simp [ports])
      have hb : b<k:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ ha,merge_low _ _ hb]
    | branchEQ a b j z =>
      have ha : a<k:=safe (by simp [ports])
      have hb : b<k:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ ha,merge_low _ _ hb]
    | read d a j =>
      have hd : d<k:=safe (by simp [ports])
      have ha : a<k:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_low _ _ ha,merge_update _ _ hd]
    | write a v j =>
      have ha : a<k:=safe (by simp [ports])
      have hv : v<k:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ ha,merge_low _ _ hv]
    | indexLiteral d v j =>
      have hd : d<k:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_update _ _ hd]
    | indexAdd d a b j =>
      have hd : d<k:=safe (by simp [ports])
      have ha : a<k:=safe (by simp [ports])
      have hb : b<k:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_low _ _ ha,merge_low _ _ hb,merge_update _ _ hd]
    | indexSub d a b j =>
      have hd : d<k:=safe (by simp [ports])
      have ha : a<k:=safe (by simp [ports])
      have hb : b<k:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_low _ _ ha,merge_low _ _ hb,merge_update _ _ hd]
    | indexMul d a b j =>
      have hd : d<k:=safe (by simp [ports])
      have ha : a<k:=safe (by simp [ports])
      have hb : b<k:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_low _ _ ha,merge_low _ _ hb,merge_update _ _ hd]
    | indexBranchLT a b j z =>
      have ha : a<k:=safe (by simp [ports])
      have hb : b<k:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ ha,merge_low _ _ hb]
    | indexToReal d a j =>
      have hd : d<k:=safe (by simp [ports])
      have ha : a<k:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_low _ _ ha,merge_update _ _ hd]
    | halt =>
      simp [step,overlay,hf]

theorem execute_wide (p : Program) (k : ℕ) (room:bound p≤k) (ticks : ℕ) (s ext : MachineState) :
    execute p ticks (overlay k ext s)=(execute p ticks s).map (overlay k ext) := by
  induction ticks generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [execute,step_wide p k room]
    cases hs : step p s with
    | none => simp [execute,hs]
    | some u => simpa only [execute,hs,Option.map_some,Option.bind_some] using ih u

end NLARootBatch.LaneGuard
end
