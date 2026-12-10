module

public import SpectralRegularisation.Implementation.RootIndividualCoordinateNormalizerWork
public import SpectralRegularisation.Implementation.RootFirstIndividualUpdateArgsWork

@[expose] public section

/-! Allocate the normalized columns and both complex cores after the
current live matrices. Raw coordinates remain available for the
unscaled implicit characteristic-polynomial program. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualCoordinateCall
open DeterministicSpectralRegularisation NLANaturalIndexCode

def layout : List Assignment :=
  [.literal 128318 0,.literal 128319 2,.add 128310 0 128318,.add 128311 31 128318,
   .mul 128317 128310 128319,.add 128312 128311 128317,.add 128313 128312 128317,
   .add 128314 128313 128319,.add 128315 128314 128319]

def prepared (s : MachineState) := run layout s

theorem layout_words (s : MachineState) :
    let f:=prepared s
    let n:=s.indices 0
    let fr:=s.indices 31
    f.indices 128310=n ∧ f.indices 128311=fr ∧ f.indices 128312=fr+2*n ∧
      f.indices 128313=fr+2*n+2*n ∧ f.indices 128314=fr+2*n+2*n+2 ∧
      f.indices 128315=fr+2*n+2*n+4 := by
  simp [prepared,layout,run,applyAssignment,destination,value,Function.update,Nat.mul_comm,Nat.add_assoc]

theorem layout_frame (s : MachineState) (i : ℕ) (hi : i < 128310 ∨ 128319 < i) :
    (prepared s).indices i=s.indices i := by
  apply run_index_outside layout s i
  intro a ha
  simp only [layout,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega

end NLARootIndividualCoordinateCall
end
