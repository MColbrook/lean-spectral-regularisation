module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterControlWork

@[expose] public section

/-! Exact final ordinary register ABI of the outer GCD program. The six
natural assignments and the caller transfer are all included in seven ticks. -/
noncomputable section
namespace NLAPolynomialFullGcdOuterReturn
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialFullGcdOuterControl

theorem return_execution (power : ℕ) (s : MachineState) (hpc : s.pc=address power 6)
    (hz : s.indices 15040=0) :
    ∃ final,execute (rootProgram power) 7 s=some final ∧ Halted (rootProgram power) final ∧
      final.indices 0=s.indices 15020 ∧ final.indices 1=0 ∧
      final.indices 15=s.indices 15021 ∧ final.indices 16=s.indices 15004 ∧
      final.indices 17=s.indices 15005 ∧ final.indices 18=s.indices 15014 ∧
      final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀ i, 19 ≤ i → final.indices i=s.indices i) := by
  let args:=NLAPolynomialFullGcdOuterProgram.returnAssignments
  let out:=run args {s with pc:=0}
  obtain ⟨ep,hp,_⟩:=program_correct args {s with pc:=0} rfl
  have execRoot:=execute_call power 6 7 (program args) (by decide) rfl s out hpc args.length ep hp
  have vals : out.indices 0=s.indices 15020 ∧ out.indices 1=0 ∧ out.indices 15=s.indices 15021 ∧
      out.indices 16=s.indices 15004 ∧ out.indices 17=s.indices 15005 ∧ out.indices 18=s.indices 15014 :=
    NLAPolynomialFullGcdOuterArguments.return_values {s with pc:=0} hz
  refine ⟨callResult power 6 7 out,?_,root_halted power _ rfl,vals.1,vals.2.1,vals.2.2.1,
    vals.2.2.2.1,vals.2.2.2.2.1,vals.2.2.2.2.2,?_,?_,?_⟩
  · simpa only [args,NLAPolynomialFullGcdOuterProgram.returnAssignments,List.length_cons,List.length_nil] using execRoot
  · exact run_memory args {s with pc:=0}
  · exact run_reals args {s with pc:=0}
  · intro i hi
    change out.indices i=s.indices i
    apply run_index_outside
    simp [args,NLAPolynomialFullGcdOuterProgram.returnAssignments,destination]
    omega

end NLAPolynomialFullGcdOuterReturn
end
