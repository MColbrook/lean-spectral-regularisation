module


public import SpectralRegularisation.Implementation.RootAssemblyTrailingMatrixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyShiftWrite
open DeterministicSpectralRegularisation NLANaturalIndexCode

def needed (j:ℕ):Prop :=
  j=91063 ∨ j=91064 ∨ j=91065 ∨ j=150082 ∨ j=114013 ∨ j=150100

theorem writer_frame (s f:MachineState) (t n d:ℕ) (nn:s.indices 150082=n) (dn:s.indices 114013=d)
    (le:d≤n) (sep:startWord n d (s.indices 91065)+2*n*d≤s.indices 150100)
    (exec:execute writeTrailing t {s with pc:=0}=some f) (halt:Halted writeTrailing f) :
    (∀ i,needed i → f.indices i=s.indices i) ∧
    ∀ j,j<s.indices 91065 ∨ s.indices 91065+2*(n*n)≤j → f.memory j=s.memory j := by
  constructor
  · intro j h
    apply execute_keeps_index writeTrailing j t {s with pc:=0} f _ exec
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold programKeepsIndex <;> decide
  · obtain ⟨u,z,ex,hz,_,_,frame⟩:=write_trailing s n d nn dn le sep
    have same := (execute_halted_trace_unique _ _ _ _ _ _ ex exec hz halt).2
    subst f
    intro j region
    apply frame
    intro r hr
    rcases region with before|after
    · left;unfold startWord;omega
    · right
      have count : (n-d)+r+1≤n:=by omega
      have rowlimit:=Nat.mul_le_mul_left n count
      have eq:n-d+d=n:=by omega
      have last:startWord n d (s.indices 91065)+2*n*r+2*d=s.indices 91065+2*(n*((n-d)+r+1)):=by
        unfold startWord
        nlinarith only [eq]
      rw [last];omega

end NLARootAssemblyShiftWrite
end
