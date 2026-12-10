module

public import SpectralRegularisation.Implementation.DiscriminantPadProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLADiscriminantPadMetadata
open DeterministicSpectralRegularisation NLANaturalIndexCode NLADiscriminantPhaseLayout
open NLADiscriminantPadProgram

def kernelJump (layout : Layout) (s : MachineState) : MachineState :=
  {s with pc:=layout.size,indices:=Function.update s.indices 34580 0}

theorem kernelReturn_execute (layout : Layout) (s : MachineState)
    (hf : (paddedKernel layout)[s.pc]?=some (kernelStop layout)) :
    execute (paddedKernel layout) 1 s=some (kernelJump layout s) := by
  simp [execute,step,hf,kernelStop,kernelJump]

theorem prepare_execute (layout : Layout) (s : MachineState) (hp : s.pc=layout.size) :
    execute (paddedKernel layout) 9 s=some (run prepareAssignments s) ∧
      (paddedKernel layout)[(run prepareAssignments s).pc]?=some (chooseStop layout) := by
  obtain ⟨he,hs⟩:=program_in_caller (kernelPrefix layout)
    (chooseCount layout++padding layout++finishBlock layout) (chooseStop layout) prepareAssignments s
    (by simpa only [kernelPrefix_length] using hp)
  rw [←as_prepare_embed] at he hs
  exact ⟨he,hs⟩

theorem prepare_fields (n K gs F : ℕ) (s : MachineState) (hZero : s.indices 34580=0)
    (hn : s.indices 40500=n) (hK : s.indices 0=K) (hGS : s.indices 16=gs) (hF : s.indices 17=F) :
    (run prepareAssignments s).indices 34583=2*n+1 ∧
      (run prepareAssignments s).indices 34584=K ∧ (run prepareAssignments s).indices 34585=gs ∧
      (run prepareAssignments s).indices 34586=F ∧ (run prepareAssignments s).indices 0=2*n+1 ∧
      (run prepareAssignments s).indices 16=gs ∧ (run prepareAssignments s).indices 17=F ∧
      (run prepareAssignments s).indices 34580=0 := by
  simp [run,prepareAssignments,applyAssignment,destination,value,hZero,hn,hK,hGS,hF,Nat.two_mul]

def countReady (layout : Layout) (s : MachineState) : MachineState :=
  {s with pc:=layout.size+12,indices:=Function.update s.indices 1 (min (s.indices 34584) (s.indices 34583))}

theorem choose_execute (layout : Layout) (s : MachineState)
    (hf : (paddedKernel layout)[s.pc]?=some (chooseStop layout)) (hZero : s.indices 34580=0) :
    execute (paddedKernel layout) 2 s=some (countReady layout s) := by
  have hTail (i : ℕ) (hi : i<2) :
      (paddedKernel layout)[layout.size+10+i]?=(chooseCount layout)[i]? := by
    have hLen : (kernelPrefix layout++preparation layout).length=layout.size+10 := by
      simp only [List.length_append,kernelPrefix_length,preparation_length]
    have hSplit : paddedKernel layout=
        (kernelPrefix layout++preparation layout)++chooseCount layout++(padding layout++finishBlock layout) := by
      simp only [paddedKernel,beforeFinish,beforePadding,List.append_assoc]
    rw [hSplit,List.append_assoc,List.getElem?_append_right (by rw [hLen];omega),hLen,Nat.add_sub_cancel_left]
    exact List.getElem?_append_left (by simpa [chooseCount] using hi)
  have h0:=hTail 0 (by decide);have h1:=hTail 1 (by decide)
  norm_num [chooseCount] at h0 h1
  by_cases h : s.indices 34584<s.indices 34583
  · simp [execute,step,hf,chooseStop,h,h0,countReady,hZero,Nat.min_eq_left (Nat.le_of_lt h)]
  · have hle : s.indices 34583 ≤ s.indices 34584 := by omega
    simp [execute,step,hf,chooseStop,h,h1,countReady,hZero,Nat.min_eq_right hle]

theorem prepare_high (s : MachineState) (i : ℕ) (hi : 34600 ≤ i) :
    (run prepareAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [prepareAssignments,destination];omega

end NLADiscriminantPadMetadata
