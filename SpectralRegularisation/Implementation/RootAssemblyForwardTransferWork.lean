module

public import SpectralRegularisation.Implementation.RootAssemblyPrivateTransferWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPrivateTransfer
open DeterministicSpectralRegularisation NLARealRegisterFrames
/-! Refines the original transfer proof. A future source must stay outside
previous writes, so forward in-place compaction is allowed. -/
theorem advance_forward {count src dst ss ds i : ℕ} {s u : MachineState} (dpos : 0<ds) (lt : i<count)
    (sep : ∀ j,j<count → ∀ k,k<j → src+j*ss≠dst+k*ds) (H : State count src dst ss ds s i u) :
    State count src dst ss ds s (i+1) (next u) := by
  have original : u.memory (u.indices 4)=s.memory (src+i*ss) := by
    rw [H.source]
    exact H.outside _ (fun j hj=>(sep i lt j (by omega)).symm)
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [next,Function.update,H.source,H.rs,Nat.add_mul,Nat.add_assoc]
  · simp [next,Function.update,H.target,H.ws,Nat.add_mul,Nat.add_assoc]
  · simpa [next,Function.update] using H.stop
  · simpa [next,Function.update] using H.rs
  · simpa [next,Function.update] using H.ws
  · simp [next,Function.update,H.counter,H.unit]
  · simpa [next,Function.update] using H.unit
  · intro j hj
    by_cases eq : j=i
    · subst j
      simp [next,H.target,original]
    · have neq : dst+j*ds≠dst+i*ds := by intro e;exact eq (Nat.eq_of_mul_eq_mul_right dpos (Nat.add_left_cancel e))
      simp [next,H.target,Function.update_of_ne neq,H.copied j (by omega)]
  · intro a ha
    have neq : a≠dst+i*ds := (ha i (by omega)).symm
    simp [next,H.target,Function.update_of_ne neq,H.outside a (fun j hj=>ha j (by omega))]

theorem loop_forward {count src dst ss ds : ℕ} (s : MachineState) (dpos : 0<ds)
    (sep : ∀ j,j<count → ∀ k,k<j → src+j*ss≠dst+k*ds) :
    ∀ left i u,i+left=count → State count src dst ss ds s i u →
      ∃ o,execute transfer (6*left+1) u=some o ∧ Halted transfer o ∧
      (∀ j,j<count → o.memory (dst+j*ds)=s.memory (src+j*ss)) ∧
      (∀ a,(∀ j,j<count → dst+j*ds≠a) → o.memory a=s.memory a) := by
  intro left
  induction left with
  | zero =>
    intro i u eq H
    simp only [Nat.add_zero] at eq
    subst i
    refine ⟨{u with pc:=8},?_,rfl,H.copied,H.outside⟩
    simp [execute,step,transfer,H.pc,H.counter,H.stop]
  | succ left ih =>
    intro i u eq H
    have hi : i<count := by omega
    have take:=one u H.pc (by rw [H.counter,H.stop];omega)
    have H':=advance_forward dpos hi sep H
    obtain ⟨o,ex,ht,word,frame⟩:=ih (i+1) (next u) (by omega) H'
    refine ⟨o,?_,ht,word,frame⟩
    rw [show 6*(left+1)+1=6+(6*left+1) by omega,execute_add,take,Option.bind_some,ex]

theorem copied_forward (count src dst ss ds : ℕ) (s : MachineState)
    (a : s.indices 4=src) (b : s.indices 5=dst) (c : s.indices 6=count) (d : s.indices 7=ss) (e : s.indices 8=ds)
    (dpos : 0<ds) (sep : ∀ j,j<count → ∀ k,k<j → src+j*ss≠dst+k*ds) :
    ∃ o,execute transfer (6*count+3) {s with pc:=0}=some o ∧ Halted transfer o ∧
      (∀ j,j<count → o.memory (dst+j*ds)=s.memory (src+j*ss)) ∧
      (∀ a,(∀ j,j<count → dst+j*ds≠a) → o.memory a=s.memory a) ∧
      (∀ k,11≤k → o.indices k=s.indices k) ∧ (∀ k,1≤k → o.registers k=s.registers k) := by
  have H : State count src dst ss ds s 0 (prepared s) := by
    constructor <;> simp [prepared,Function.update,a,b,c,d,e]
  obtain ⟨o,ex,halt,word,frame⟩:=loop_forward s dpos sep count 0 (prepared s) (by omega) H
  have run : execute transfer (6*count+3) {s with pc:=0}=some o := by
    rw [show 6*count+3=2+(6*count+1) by omega,execute_add,start,Option.bind_some,ex]
  refine ⟨o,run,halt,word,frame,?_,?_⟩
  · intro k hk
    apply execute_keeps_index transfer k _ {s with pc:=0} o _ run
    simp [programKeepsIndex,transfer,Instruction.indexDestination];omega
  · exact NLARealRegisterFrames.execute_keeps_large_reals transfer 1 _ {s with pc:=0} o (by unfold NLARealRegisterFrames.programRealWritesBelow;decide) run


end NLARootAssemblyPrivateTransfer
end
