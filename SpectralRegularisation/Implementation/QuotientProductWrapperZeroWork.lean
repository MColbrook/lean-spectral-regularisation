module

public import SpectralRegularisation.Implementation.QuotientProductWrapperPositiveWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductWrapperZero
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAQuotientProductWrapperProgram NLAQuotientProductWrapperCalls
open NLAQuotientProductWrapperCached NLAQuotientProductWrapperGeometry
open NLAQuotientProductWrapperEffects NLAQuotientProductWrapperPositive

theorem zero_execution (a b out : ℕ) (p q : Polynomial ℂ) (s : MachineState)
    (hpc : s.pc=0) (hP : s.indices 0=0) (ha : s.indices 15=a)
    (hb : s.indices 16=b) (ho : s.indices 17=out) :
    ∃f,execute wrapperProgram 23 s=some f ∧ f.pc=address 13 ∧
      Result 0 out p q s f ∧ f.memory=s.memory := by
 let u:=prepared 0 1 setupAssignments s
 have he0:=setup_execution 0 1 setupAssignments (by decide) rfl s
  (by simpa only [address,List.take_zero,List.sum_nil] using hpc)
 have hready:=setup_ready 0 a b out {s with pc:=0} hP ha hb ho
 have hcu : Core 0 a b out u :=
  core_transfer 0 a b out _ u hready.1 (by intros;rfl)
 let v : MachineState:={u with pc:=address 12}
 have he1 : execute wrapperProgram 1 u=some v := by
  have he:=branch_execution 1 76000 76091 (address 12) (address 2) (by decide) rfl u rfl
  have hh : u.indices 76000<u.indices 76091 := by rw [hcu.count_eq,hcu.one_eq];decide
  simpa only [hh,if_true] using he
 let f:=prepared 12 13 returnAssignments v
 have he2:=setup_execution 12 13 returnAssignments (by decide) rfl v rfl
 have hmetadata:=return_ready 0 a b out {v with pc:=0}
  (core_pc 0 a b out 0 v (core_pc 0 a b out (address 12) u hcu))
 have hmemory : f.memory=s.memory := by
  rw [prepared_memory]
  exact prepared_memory 0 1 setupAssignments s
 have heffect : Effect 0 out s f :=
  effect_trans 0 out s v f
   (effect_pc 0 out (address 12) s u
    (prepared_effect 0 out 0 1 setupAssignments (by simp [setupAssignments,destination]) s))
   (prepared_effect 0 out 12 13 returnAssignments (by simp [returnAssignments,destination]) v)
 refine ⟨f,?_,rfl,⟨hmetadata,?_,heffect⟩,hmemory⟩
 · change execute wrapperProgram ((setupAssignments.length+1)+(1+(returnAssignments.length+1))) s=some f
   rw [execute_add,he0,Option.bind_some,execute_add,he1,Option.bind_some,he2]
 · intro i hi
   omega

end NLAQuotientProductWrapperZero
