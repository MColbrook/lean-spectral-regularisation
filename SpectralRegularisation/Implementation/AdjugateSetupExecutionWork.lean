module

public import SpectralRegularisation.Implementation.AdjugateRowTransitionsWork

@[expose] public section

noncomputable section
namespace NLAAdjugateSetupExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAAdjugateProgram NLAAdjugateCache
open NLAAdjugateStage NLAAdjugateScalarStages NLAAdjugateStateInvariant

theorem setup_execute (k source output : ℕ) (s : MachineState)
 (hp : s.pc=0) (h0 : s.indices 0=k) (h15 : s.indices 15=source) (h16 : s.indices 16=output) :
 ∃ final,execute adjugateProgram 22 s=some final ∧ final.pc=address 2 ∧
 OuterInvariant k source output s 0 final := by
 let a:=assignmentResult 0 1 setupAssignments s
 have hStart : s.pc=address 0 := by simpa [address] using hp
 have heA : execute adjugateProgram 18 s=some a := by
  simpa [a,setupAssignments] using assignments_execute 0 1 setupAssignments (by decide) rfl s hStart
 let b : MachineState:={a with pc:=0}
 let u:=realReady b
 obtain ⟨he,hh⟩:=realSetup_execute b rfl
 have heB:=execute_call 1 2 realSetupProgram (by decide) rfl a u rfl 3 he hh
 let final:=callResult 1 2 u
 have hex : execute adjugateProgram 22 s=some final := by
  change execute adjugateProgram (18+4) s=some final
  rw [execute_add,heA,Option.bind_some]
  exact heB
 have hca : StaticCache k source output a := by
  exact static_transfer k source output _ _ (setup_static k source output {s with pc:=0} h0 h15 h16)
   (fun _ _=>rfl)
 have hpos : a.indices 54004=0 ∧ a.indices 54005=0 ∧ a.indices 54013=output := by
  simpa [a,assignmentResult,callResult,relocateState] using setup_position k source output {s with pc:=0} h0 h15 h16
 have hm : final.memory=s.memory := assignment_memory 0 1 setupAssignments s
 refine ⟨final,hex,rfl,?_⟩
 refine ⟨static_transfer k source output a final hca (fun _ _=>rfl),?_,?_,?_,?_,?_,?_,?_,?_⟩
 · exact hpos.1
 · simpa [final,u,callResult,relocateState,realReady,b] using hpos.2.2
 · simp [final,u,callResult,relocateState,realReady,b]
 · simp [final,u,callResult,relocateState,realReady,b]
 · intro i j hi;omega
 · intro x hx;exact congrFun hm x
 · intro i hi
   exact assignment_high 0 1 setupAssignments (by simp) s i hi
 · intro i hi
   have hr : final.registers i=a.registers i := by
    simp [final,u,callResult,relocateState,realReady,b,
     show i≠32 by omega,show i≠33 by omega,show i≠34 by omega]
   exact hr.trans (congrFun (assignment_reals 0 1 setupAssignments s) i)

end NLAAdjugateSetupExecution
end
