module

public import SpectralRegularisation.Implementation.RootNaturalRegisterFrameWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Save the two already-written trial/proxy addresses across arbitrary
fixed correction code. The saved addresses are in ordinary natural
registers, above every index that the chosen code can write. -/
noncomputable section
set_option autoImplicit false
namespace NLARootReferenceSavedPointers
open DeterministicSpectralRegularisation NLARootNaturalRegisterCompiler NLANaturalIndexCode

def base (consumer : Program) : ℕ := 140001+(naturalWrites consumer).toFinset.sup id

theorem low_base (p : Program) : 140000<base p := by unfold base;omega

theorem saved_outside (p : Program) (k : ℕ) : base p+k∉naturalWrites p := by
  intro mem
  have bound : base p+k≤(naturalWrites p).toFinset.sup id :=
    Finset.le_sup (f:=id) (List.mem_toFinset.mpr mem)
  unfold base at bound
  omega

def saves (p : Program) (trial proxy : ℕ) : List Assignment :=
  [.literal (base p+2) 0,.add (base p) trial (base p+2),.add (base p+1) proxy (base p+2)]

def saved (p : Program) (trial proxy : ℕ) (s : MachineState) : MachineState :=
  run (saves p trial proxy) {s with pc:=0}

theorem save_correct (p : Program) (trial proxy : ℕ) (s : MachineState) (t0 : trial≤140000) (e0 : proxy≤140000) :
    let f:=saved p trial proxy s
    execute (program (saves p trial proxy)) 3 {s with pc:=0}=some f ∧ Halted (program (saves p trial proxy)) f ∧
    f.memory=s.memory ∧ f.registers=s.registers ∧ (∀ i,i≤140000 → f.indices i=s.indices i) ∧
    f.indices (base p)=s.indices trial ∧ f.indices (base p+1)=s.indices proxy := by
  intro f
  have ex:=program_correct (saves p trial proxy) {s with pc:=0} rfl
  have hi:=low_base p
  refine ⟨ex.1,ex.2.1,run_memory _ _,run_reals _ _,?_,?_,?_⟩
  · intro i h
    apply run_index_outside
    simp only [saves,List.mem_cons,List.not_mem_nil,or_false]
    rintro a (rfl|rfl|rfl) <;> dsimp only [destination] <;> omega
  · simp [f,saved,saves,run,applyAssignment,destination,value,Function.update_apply,
      show trial≠base p+2 by omega]
  · simp [f,saved,saves,run,applyAssignment,destination,value,Function.update_apply,
      show proxy≠base p by omega,show proxy≠base p+2 by omega]

theorem recover (p : Program) (ticks trial proxy : ℕ) (s out : MachineState)
    (t0 : trial≤140000) (e0 : proxy≤140000)
    (ex : execute p ticks {(saved p trial proxy s) with pc:=0}=some out) :
    out.indices (base p)=s.indices trial ∧ out.indices (base p+1)=s.indices proxy := by
  have h:=save_correct p trial proxy s t0 e0
  have a:=execute_index_frame p ticks _ _ (base p+0) (saved_outside p 0) ex
  have b:=execute_index_frame p ticks _ _ (base p+1) (saved_outside p 1) ex
  exact ⟨a.trans h.2.2.2.2.2.1,b.trans h.2.2.2.2.2.2⟩

end NLARootReferenceSavedPointers
end
