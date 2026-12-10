module

public import SpectralRegularisation.Implementation.AdjugateSelectionCacheWork
public import SpectralRegularisation.Implementation.AdjugateArgumentFramesWork
public import SpectralRegularisation.Implementation.AdjugateMaximumAlgebraWork

@[expose] public section

noncomputable section
namespace NLAAdjugateSelectionExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAAdjugateProgram NLAAdjugateCache
open NLAAdjugateStage NLAAdjugateSelectionCache NLAAdjugateArgumentFrames

theorem guard_instruction : adjugateProgram[address 13]?=
 some (.indexBranchLT 54000 54099 (address 14) (address 15)) := by
 rw [program_split 13 (by decide),←beforeBlocks_length 13 (by decide)]
 simp [block]

theorem selection_stage_pos (k source output q : ℕ) (s : MachineState)
 (hp : s.pc=address 13) (h : StaticCache k source output s)
 (hk : 0<k) (hq : q<k*k) (h4 : s.indices 4=q) :
 ∃ ticks final,execute adjugateProgram ticks s=some final ∧ final.pc=address 18 ∧
 ticks ≤ 3*k+13 ∧ StaticCache k source output final ∧
 final.indices 54020=q/k ∧ final.indices 54021=q%k ∧ final.indices 54022=1 ∧
 final.memory=s.memory ∧ final.registers=s.registers ∧
 (∀ i,54100 ≤ i → final.indices i=s.indices i) := by
 let a : MachineState:={s with pc:=address 15}
 have hGuard : execute adjugateProgram 1 s=some a := by
  have hNo : ¬k<1 := by omega
  simp [execute,step,hp,guard_instruction,h.order,h.one,hNo,a]
 let b:=assignmentResult 15 16 divisionAssignments a
 have heB : execute adjugateProgram 3 a=some b := by
  simpa [b,divisionAssignments] using assignments_execute 15 16 divisionAssignments (by decide) rfl a rfl
 have hReady : b.indices 0=q ∧ b.indices 1=k := by
  simp [b,assignmentResult,callResult,relocateState,divisionAssignments,run,applyAssignment,
   destination,value,a,h4,h.order,h.zero]
 let initial : MachineState:={b with pc:=0}
 obtain ⟨tm,u,he,hh,ht,h2,h3,hm,hr,hi⟩:=NLAAdjugateIndexDivision.divisionProgram_correct q k initial
  rfl hReady.1 hReady.2 hk
 have heU:=execute_call 16 17 divisionProgram (by decide) rfl b u rfl tm he hh
 let d:=callResult 16 17 u
 have hiD : ∀ i,54000 ≤ i → d.indices i=s.indices i := by
  intro i hI
  exact (hi i (by omega)).trans (result_indices 15 16 divisionAssignments (by simp) a i hI)
 have hD : StaticCache k source output d := static_transfer k source output s d h hiD
 let final:=assignmentResult 17 18 selectedAssignments d
 have hSelect : execute adjugateProgram 4 d=some final := by
  simpa [final,selectedAssignments] using assignments_execute 17 18 selectedAssignments (by decide) rfl d rfl
 have hFinal : StaticCache k source output final :=
  static_transfer k source output _ _
   (selection_static k source output selectedAssignments (by simp) {d with pc:=0}
    (static_pc k source output 0 d hD)) (fun _ _=>rfl)
 have hSelected : final.indices 54020=q/k ∧ final.indices 54021=q%k ∧ final.indices 54022=1 := by
  simpa [final,assignmentResult,callResult,relocateState] using selected_ready (q/k) (q%k) {d with pc:=0} h2 h3 hD.zero
 have hmD : d.memory=s.memory := by
  funext x
  exact (congrFun hm x).trans (congrFun (assignment_memory 15 16 divisionAssignments a) x)
 have hrD : d.registers=s.registers := by
  funext i
  exact (congrFun hr i).trans (congrFun (assignment_reals 15 16 divisionAssignments a) i)
 have hex : execute adjugateProgram (1+(3+((tm+1)+4))) s=some final := by
  rw [execute_add,hGuard,Option.bind_some,execute_add,heB,Option.bind_some,
   execute_add,heU,Option.bind_some]
  exact hSelect
 refine ⟨1+(3+((tm+1)+4)),final,hex,rfl,?_,hFinal,hSelected.1,hSelected.2.1,hSelected.2.2,?_,?_,?_⟩
 · have hQ: q/k<k := (NLAAdjugateMaximumAlgebra.flattened_indices k q hk hq).1
   omega
 · funext x
   exact (congrFun (assignment_memory 17 18 selectedAssignments d) x).trans (congrFun hmD x)
 · funext i
   exact (congrFun (assignment_reals 17 18 selectedAssignments d) i).trans (congrFun hrD i)
 · intro i hi
   exact (assignment_high 17 18 selectedAssignments (by simp) d i hi).trans (hiD i (by omega))

theorem selection_stage_zero (source output : ℕ) (s : MachineState)
 (hp : s.pc=address 13) (h : StaticCache 0 source output s) :
 ∃ final,execute adjugateProgram 5 s=some final ∧ final.pc=address 18 ∧
 StaticCache 0 source output final ∧
 final.indices 54020=0 ∧ final.indices 54021=0 ∧ final.indices 54022=0 ∧
 final.memory=s.memory ∧ final.registers=s.registers ∧
 (∀ i,54100 ≤ i → final.indices i=s.indices i) := by
 let a : MachineState:={s with pc:=address 14}
 have hGuard : execute adjugateProgram 1 s=some a := by
  simp [execute,step,hp,guard_instruction,h.order,h.one,a]
 let final:=assignmentResult 14 18 emptyAssignments a
 have heA : execute adjugateProgram 4 a=some final := by
  simpa [final,emptyAssignments] using assignments_execute 14 18 emptyAssignments (by decide) rfl a rfl
 have hA : StaticCache 0 source output a := static_pc 0 source output (address 14) s h
 have hFinal : StaticCache 0 source output final :=
  static_transfer 0 source output _ _
   (selection_static 0 source output emptyAssignments (by simp) {a with pc:=0}
    (static_pc 0 source output 0 a hA)) (fun _ _=>rfl)
 have hSelected : final.indices 54020=0 ∧ final.indices 54021=0 ∧ final.indices 54022=0 := by
  simpa [final,assignmentResult,callResult,relocateState] using empty_ready {a with pc:=0}
 have hex : execute adjugateProgram 5 s=some final := by
  change execute adjugateProgram (1+4) s=some final
  rw [execute_add,hGuard,Option.bind_some]
  exact heA
 refine ⟨final,hex,rfl,hFinal,hSelected.1,hSelected.2.1,hSelected.2.2,?_,?_,?_⟩
 · funext x
   exact congrFun (assignment_memory 14 18 emptyAssignments a) x
 · funext i
   exact congrFun (assignment_reals 14 18 emptyAssignments a) i
 · intro i hi
   exact assignment_high 14 18 emptyAssignments (by simp) a i hi

end NLAAdjugateSelectionExecution
end
