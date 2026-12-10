module

public import SpectralRegularisation.Implementation.RootOldPoleOuterLayoutWork

@[expose] public section

/-! Honest four-buffer geometry including the old outer kernel's full
workspace. These bounds hold for n=0 and impose no input-value condition. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualComplexRankOneUpdateGeometry
open DeterministicSpectralRegularisation

def fillBase (q R : ℕ) (initial : MachineState) : ℕ :=
  NLARootOldPoleOuterLayout.endPointer q R (initial.indices 0) (initial.indices 31)
def scaledBase (q R : ℕ) (initial : MachineState) : ℕ :=
  fillBase q R initial+2*(initial.indices 0*initial.indices 0)
def outputBase (q R : ℕ) (initial : MachineState) : ℕ :=
  fillBase q R initial+4*(initial.indices 0*initial.indices 0)
def finalBase (q R : ℕ) (initial : MachineState) : ℕ :=
  fillBase q R initial+6*(initial.indices 0*initial.indices 0)

theorem outer_covers (q R : ℕ) (initial : MachineState) :
    initial.indices 31+2*(initial.indices 0*initial.indices 0) ≤ fillBase q R initial :=
  NLARootOldPoleOuterLayout.end_covers_output q R (initial.indices 0) (initial.indices 31)

theorem buffer_order (q R : ℕ) (initial : MachineState) :
    initial.indices 31 ≤ fillBase q R initial ∧
      fillBase q R initial ≤ scaledBase q R initial ∧
      scaledBase q R initial ≤ outputBase q R initial ∧
      outputBase q R initial ≤ finalBase q R initial := by
  have h:=outer_covers q R initial
  unfold scaledBase outputBase finalBase
  omega

theorem next_buffers (q R : ℕ) (initial : MachineState) :
    fillBase q R initial+2*(initial.indices 0*initial.indices 0)=scaledBase q R initial ∧
      scaledBase q R initial+2*(initial.indices 0*initial.indices 0)=outputBase q R initial ∧
      outputBase q R initial+2*(initial.indices 0*initial.indices 0)=finalBase q R initial := by
  unfold scaledBase outputBase finalBase
  omega

theorem final_expanded (q R : ℕ) (initial : MachineState) :
    finalBase q R initial=initial.indices 31+10*(initial.indices 0*initial.indices 0)+
      2*initial.indices 0+NLARootOldPoleOuterLayout.paddingCost q R := by
  unfold finalBase fillBase NLARootOldPoleOuterLayout.endPointer
  omega

theorem all_buffer_spans (q R : ℕ) (initial : MachineState) :
    initial.indices 31+2*(initial.indices 0*initial.indices 0) ≤ finalBase q R initial ∧
      (initial.indices 31 ≤ fillBase q R initial ∧ fillBase q R initial+2*(initial.indices 0*initial.indices 0) ≤ finalBase q R initial) ∧
      (initial.indices 31 ≤ scaledBase q R initial ∧ scaledBase q R initial+2*(initial.indices 0*initial.indices 0) ≤ finalBase q R initial) ∧
      (initial.indices 31 ≤ outputBase q R initial ∧ outputBase q R initial+2*(initial.indices 0*initial.indices 0) ≤ finalBase q R initial) := by
  have ho:=outer_covers q R initial
  have hb:=buffer_order q R initial
  have hn:=next_buffers q R initial
  omega

end NLAIndividualComplexRankOneUpdateGeometry
end
