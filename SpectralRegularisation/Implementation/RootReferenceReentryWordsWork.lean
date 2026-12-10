module

public import SpectralRegularisation.Implementation.RootReferenceSavedPointersWork
public import SpectralRegularisation.Implementation.RootGeneralCorrectionPortsWork

@[expose] public section

/-! Marshal the trial and correction buffers for an ordinary wordwise
matrix sum, then install the new reference in the selector's ABI. -/
noncomputable section
set_option autoImplicit false
namespace NLARootReferenceContinuation
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLARootReferenceSavedPointers
  NLARootGeneralAuxiliaryProduct

def addArgs (p : Program) : List Assignment := [.literal 30 0,.add 15 (base p) 30,
  .add 16 128053 30,.add 17 128054 30,.mul 6 129000 129000,.add 0 6 6]

def installArgs (p : Program) : List Assignment := [.literal 30 0,.add 120001 128054 30,
  .add 120002 129011 30,.add 120003 128045 30,.add 120004 129007 30,.add 118000 (base p+1) 30,
  .add 31 120001 0,.add 0 129000 30]

theorem add_words (p : Program) (s : MachineState) :
    let b:=run (addArgs p) s
    b.indices 0=2*s.indices 129000*s.indices 129000 ∧ b.indices 15=s.indices (base p) ∧
    b.indices 16=bank s 53 ∧ b.indices 17=bank s 54 ∧
      (∀ i : ℕ, 128000 ≤ i → b.indices i = s.indices i) := by
  intro b
  have hi:=low_base p
  have e : base p≠30:=by omega
  constructor
  · simp [b,addArgs,run,applyAssignment,destination,value,Function.update_apply];ring
  refine ⟨?_,?_,?_,?_⟩
  · simp [b,addArgs,run,applyAssignment,destination,value,e]
  · rfl
  · rfl
  · intro i bound;apply run_index_outside
    simp only [addArgs,List.mem_cons,List.not_mem_nil,or_false]
    rintro a (rfl|rfl|rfl|rfl|rfl|rfl) <;> dsimp only [destination] <;> omega

theorem install_words (p : Program) (s : MachineState) :
    let f:=run (installArgs p) s
    f.indices 120001=bank s 54 ∧ f.indices 120002=s.indices 129011 ∧ f.indices 120003=bank s 45 ∧
      f.indices 120004=s.indices 129007 ∧ f.indices 118000=s.indices (base p+1) ∧
      f.indices 31=bank s 54+s.indices 0 ∧ f.indices 0=s.indices 129000 := by
  intro f
  have hi:=low_base p
  have e : base p+1≠30:=by omega
  simp [f,installArgs,run,applyAssignment,destination,value,bank,e,
    show base p+1≠120001 by omega,show base p+1≠120002 by omega,show base p+1≠120003 by omega,
    show base p+1≠120004 by omega]

end NLARootReferenceContinuation
end
