module


public import SpectralRegularisation.Implementation.RootAssemblyPrivateEntryWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridBuild
open DeterministicSpectralRegularisation NLANaturalIndexCode

def addresses : List Assignment :=
  [.literal 70 1,.literal 71 2,.literal 72 5,.mul 60 49 71,.add 60 40 60,.add 61 60 70,
   .mul 62 50 71,.add 62 41 62,.add 63 62 70,.add 64 42 49,
   .mul 65 48 72,.add 65 43 65,.add 66 65 70,.add 67 66 70,.add 68 67 70,.add 69 68 70]

def located (s : MachineState) := run addresses {s with pc:=0}

theorem address_run (s : MachineState) :
    execute (program addresses) 16 {s with pc:=0}=some (located s) ∧ Halted (program addresses) (located s) :=
  ⟨(program_correct addresses {s with pc:=0} rfl).1,(program_correct addresses {s with pc:=0} rfl).2.1⟩

theorem address_fields (s : MachineState) :
    let f:=located s
    f.indices 60=s.indices 40+2*s.indices 49 ∧ f.indices 61=s.indices 40+2*s.indices 49+1 ∧
    f.indices 62=s.indices 41+2*s.indices 50 ∧ f.indices 63=s.indices 41+2*s.indices 50+1 ∧
    f.indices 64=s.indices 42+s.indices 49 ∧
    (∀ j,j<5 → f.indices (65+j)=s.indices 43+5*s.indices 48+j) ∧
    f.registers=s.registers ∧ f.memory=s.memory ∧
    ∀ j,j<60 ∨ 73≤j → f.indices j=s.indices j := by
  intro f
  refine ⟨?_,?_,?_,?_,?_,?_,run_reals _ _,run_memory _ _,?_⟩
  · simp [f,located,addresses,run,applyAssignment,destination,value,Nat.mul_comm]
  · simp [f,located,addresses,run,applyAssignment,destination,value,Nat.mul_comm]
  · simp [f,located,addresses,run,applyAssignment,destination,value,Nat.mul_comm]
  · simp [f,located,addresses,run,applyAssignment,destination,value,Nat.mul_comm]
  · simp [f,located,addresses,run,applyAssignment,destination,value]
  · intro j hj
    interval_cases j <;> simp [f,located,addresses,run,applyAssignment,destination,value,Nat.mul_comm,Nat.add_assoc]
  · intro j hj
    apply run_index_outside
    simp [addresses,destination];omega

end NLARootAssemblyGridBuild
end
