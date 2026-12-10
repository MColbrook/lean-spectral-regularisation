module

public import SpectralRegularisation.Implementation.RootNaturalRegisterFrameWork

@[expose] public section

/-! Running a program with extra values in statically disjoint registers
preserves the original trace and every memory word, including failed
division and invalid fetch. Both registers files use the same cutoff. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPrivateRegisters
open DeterministicSpectralRegularisation

def ports : Instruction → List ℕ
  | .literal d _ _ => [d]
  | .copy d a _ => [d,a]
  | .add d a b _ => [d,a,b]
  | .sub d a b _ => [d,a,b]
  | .mul d a b _ => [d,a,b]
  | .div d a b _ => [d,a,b]
  | .branchLT a b _ _ => [a,b]
  | .branchEQ a b _ _ => [a,b]
  | .read d a _ => [d,a]
  | .write a v _ => [a,v]
  | .indexLiteral d _ _ => [d]
  | .indexAdd d a b _ => [d,a,b]
  | .indexSub d a b _ => [d,a,b]
  | .indexMul d a b _ => [d,a,b]
  | .indexBranchLT a b _ _ => [a,b]
  | .indexToReal d a _ => [d,a]
  | .halt => []

def bound (p : Program) := 140001+((p.flatMap ports).toFinset.sup id)

theorem port_lt {p : Program} {u : Instruction} (mem : u∈p) {j : ℕ} (hj : j∈ports u) : j<bound p := by
  have inside : j∈(p.flatMap ports).toFinset := List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨u,mem,hj⟩)
  have := Finset.le_sup (f:=id) inside
  change j ≤ (p.flatMap ports).toFinset.sup id at this
  unfold bound
  omega

def merge {V : Type*} (k : ℕ) (f g : ℕ → V) (x : ℕ) := if x<k then f x else g x

theorem merge_low {V : Type*} (f g : ℕ→V) {k x : ℕ} (hx : x<k) : merge k f g x=f x := if_pos hx

theorem merge_update {V : Type*} (f g : ℕ→V) {k d : ℕ} (hd : d<k) (v : V) :
    Function.update (merge k f g) d v=merge k (Function.update f d v) g := by
  funext x
  by_cases eq : x=d
  · subst x; simp [merge,hd]
  · simp [merge,Function.update_of_ne eq,eq]

def overlay (k : ℕ) (ext s : MachineState) : MachineState :=
  {s with registers:=merge k s.registers ext.registers,indices:=merge k s.indices ext.indices}

theorem step_overlay (p : Program) (s ext : MachineState) :
    step p (overlay (bound p) ext s)=(step p s).map (overlay (bound p) ext) := by
  classical
  cases hf : p[s.pc]? with
  | none => simp [step,overlay,hf]
  | some inst =>
    have safe {j : ℕ} (h : j∈ports inst) : j<bound p := port_lt (List.mem_of_getElem? hf) h
    cases inst with
    | literal d q j =>
      have hd : d<bound p:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_update _ _ hd]
    | copy d a j =>
      have hd : d<bound p:=safe (by simp [ports])
      have ha : a<bound p:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_low _ _ ha,merge_update _ _ hd]
    | add d a b j =>
      have hd : d<bound p:=safe (by simp [ports])
      have ha : a<bound p:=safe (by simp [ports])
      have hb : b<bound p:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_low _ _ ha,merge_low _ _ hb,merge_update _ _ hd]
    | sub d a b j =>
      have hd : d<bound p:=safe (by simp [ports])
      have ha : a<bound p:=safe (by simp [ports])
      have hb : b<bound p:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_low _ _ ha,merge_low _ _ hb,merge_update _ _ hd]
    | mul d a b j =>
      have hd : d<bound p:=safe (by simp [ports])
      have ha : a<bound p:=safe (by simp [ports])
      have hb : b<bound p:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_low _ _ ha,merge_low _ _ hb,merge_update _ _ hd]
    | div d a b j =>
      have hd : d<bound p:=safe (by simp [ports])
      have ha : a<bound p:=safe (by simp [ports])
      have hb : b<bound p:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_low _ _ ha,merge_low _ _ hb,merge_update _ _ hd]
      split <;> rfl
    | branchLT a b j z =>
      have ha : a<bound p:=safe (by simp [ports])
      have hb : b<bound p:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ ha,merge_low _ _ hb]
    | branchEQ a b j z =>
      have ha : a<bound p:=safe (by simp [ports])
      have hb : b<bound p:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ ha,merge_low _ _ hb]
    | read d a j =>
      have hd : d<bound p:=safe (by simp [ports])
      have ha : a<bound p:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_low _ _ ha,merge_update _ _ hd]
    | write a v j =>
      have ha : a<bound p:=safe (by simp [ports])
      have hv : v<bound p:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ ha,merge_low _ _ hv]
    | indexLiteral d v j =>
      have hd : d<bound p:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_update _ _ hd]
    | indexAdd d a b j =>
      have hd : d<bound p:=safe (by simp [ports])
      have ha : a<bound p:=safe (by simp [ports])
      have hb : b<bound p:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_low _ _ ha,merge_low _ _ hb,merge_update _ _ hd]
    | indexSub d a b j =>
      have hd : d<bound p:=safe (by simp [ports])
      have ha : a<bound p:=safe (by simp [ports])
      have hb : b<bound p:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_low _ _ ha,merge_low _ _ hb,merge_update _ _ hd]
    | indexMul d a b j =>
      have hd : d<bound p:=safe (by simp [ports])
      have ha : a<bound p:=safe (by simp [ports])
      have hb : b<bound p:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_low _ _ ha,merge_low _ _ hb,merge_update _ _ hd]
    | indexBranchLT a b j z =>
      have ha : a<bound p:=safe (by simp [ports])
      have hb : b<bound p:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ ha,merge_low _ _ hb]
    | indexToReal d a j =>
      have hd : d<bound p:=safe (by simp [ports])
      have ha : a<bound p:=safe (by simp [ports])
      simp [step,overlay,hf,merge_low _ _ hd,merge_low _ _ ha,merge_update _ _ hd]
    | halt =>
      simp [step,overlay,hf]

theorem execute_overlay (p : Program) (ticks : ℕ) (s ext : MachineState) :
    execute p ticks (overlay (bound p) ext s)=(execute p ticks s).map (overlay (bound p) ext) := by
  induction ticks generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [execute,step_overlay]
    cases hs : step p s with
    | none => simp [execute,hs]
    | some u => simpa only [execute,hs,Option.map_some,Option.bind_some] using ih u

end NLARootPrivateRegisters
end
