module

public import SpectralRegularisation.Implementation.BrentKungGeneralSetupWork

@[expose] public section

noncomputable section
namespace NLABrentKungGeneralDispatch
open DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend NLABrentKungGeneralProgram

def dispatchResult (backend : UniformBackend) (power next : ℕ) (s : MachineState) : MachineState :=
  {s with pc:=address backend power next,indices:=Function.update s.indices 7 0}

theorem dispatch_fetch (backend : UniformBackend) (power i : ℕ) (hi : i<3) :
    (generalProgram backend power)[address backend power 2+i]?=(dispatchProgram backend power)[i]? := by
  rw [root_split backend power 2 (by decide),←beforeBlocks_length backend power 2 (by decide)]
  rw [List.append_assoc,List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left]
  · rfl
  · simpa only [block,dispatchProgram,List.length_cons,List.length_nil] using hi

theorem dispatch_zero (backend : UniformBackend) (power : ℕ) (s : MachineState)
    (hpc : s.pc=address backend power 2) (hZero : s.indices 19=1) :
    execute (generalProgram backend power) 2 s=some (dispatchResult backend power 3 s) := by
  have h0:=dispatch_fetch backend power 0 (by decide)
  have h1:=dispatch_fetch backend power 1 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [dispatchProgram,List.getElem?_cons_zero,List.getElem?_cons_succ] at h0 h1
  simp [execute,step,hpc,h0,h1,hZero,dispatchResult]

theorem dispatch_one (backend : UniformBackend) (power : ℕ) (s : MachineState)
    (hpc : s.pc=address backend power 2) (hZero : s.indices 19=0) (hDegree : s.indices 1=0) :
    execute (generalProgram backend power) 3 s=some (dispatchResult backend power 4 s) := by
  have h0:=dispatch_fetch backend power 0 (by decide)
  have h1:=dispatch_fetch backend power 1 (by decide)
  have h2:=dispatch_fetch backend power 2 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [dispatchProgram,List.getElem?_cons_zero,List.getElem?_cons_succ] at h0 h1 h2
  simp [execute,step,hpc,h0,h1,h2,hZero,hDegree,dispatchResult]

theorem dispatch_positive (backend : UniformBackend) (power : ℕ) (s : MachineState)
    (hpc : s.pc=address backend power 2) (hZero : s.indices 19=0) (hDegree : 0<s.indices 1) :
    execute (generalProgram backend power) 3 s=some (dispatchResult backend power 6 s) := by
  have h0:=dispatch_fetch backend power 0 (by decide)
  have h1:=dispatch_fetch backend power 1 (by decide)
  have h2:=dispatch_fetch backend power 2 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [dispatchProgram,List.getElem?_cons_zero,List.getElem?_cons_succ] at h0 h1 h2
  simp [execute,step,hpc,h0,h1,h2,hZero,hDegree,dispatchResult]

theorem dispatchResult_memory (backend : UniformBackend) (power next : ℕ) (s : MachineState) :
    (dispatchResult backend power next s).memory=s.memory := rfl

theorem dispatchResult_registers (backend : UniformBackend) (power next : ℕ) (s : MachineState) :
    (dispatchResult backend power next s).registers=s.registers := rfl

theorem dispatchResult_indices (backend : UniformBackend) (power next i : ℕ) (s : MachineState)
    (hi : i ≠ 7) : (dispatchResult backend power next s).indices i=s.indices i := by
  simp only [dispatchResult,Function.update_of_ne hi]

end NLABrentKungGeneralDispatch
end
