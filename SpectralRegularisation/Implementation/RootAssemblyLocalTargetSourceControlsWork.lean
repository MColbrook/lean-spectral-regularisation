module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSourcePathWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLANaturalIndexCode
def sourceControlPairs:List (ℕ×ℕ):=[(190490,193270),(190492,193271),(190491,193272),(190425,193273),
  (190365,193274),(190302,193275),(190340,193276),(190544,193277)]
def sourceControlCopies(restore:Bool):List Assignment:=(.literal 193279 0)::sourceControlPairs.map fun p=>
  if restore then .add p.1 p.2 193279 else .add p.2 p.1 193279
theorem source_control_copies(restore:Bool)(a:MachineState)(pc:a.pc=0):
    let f:=run (sourceControlCopies restore) a
    execute (program (sourceControlCopies restore)) 9 a=some f ∧ Halted (program (sourceControlCopies restore)) f ∧
      (∀ u v,(u,v)∈sourceControlPairs → if restore then f.indices u=a.indices v else f.indices v=a.indices u) ∧
      f.memory=a.memory ∧ f.registers=a.registers ∧ ∀ j,j∉(sourceControlCopies restore).map destination → f.indices j=a.indices j:=by
  intro f
  have tr:=program_correct (sourceControlCopies restore) a pc
  refine ⟨tr.1,tr.2.1,?_,run_memory _ _,run_reals _ _,?_⟩
  · intro u v hit;simp only [sourceControlPairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
    rcases hit with a|a|a|a|a|a|a|a <;>obtain ⟨rfl,rfl⟩:=a <;>cases restore <;>
      simp [f,sourceControlCopies,sourceControlPairs,run,applyAssignment,destination,value]
  · intro j safe;apply run_index_outside;intro op hit bad;exact safe (List.mem_map.mpr ⟨op,hit,bad.symm⟩)
theorem restore_query_source {k T start live:ℕ}{x:Fin k→ℂ}{original a:MachineState}
    (v:QuerySource x T start live original)(pc:a.pc=0)(keep:∀u j,(u,j)∈sourceControlPairs → a.indices j=original.indices u)
    (alive:live≤a.indices 31)(ram:∀y,y<live → a.memory y=original.memory y):
    let f:=run (sourceControlCopies true) a
    execute (program (sourceControlCopies true)) 9 a=some f ∧ Halted (program (sourceControlCopies true)) f ∧ QuerySource x T start live f ∧
    (∀ j,j∉(sourceControlCopies true).map destination → f.indices j=a.indices j) ∧ f.memory=a.memory ∧ f.registers=a.registers:=by
  intro f
  obtain ⟨op,hf,ports,mem,re,ix⟩:=source_control_copies true a pc
  have present:live≤f.indices 31:=by rw [ix _ (by decide)];exact alive
  refine ⟨op,hf,v.move present (fun y small=>(congrFun mem y).trans (ram y small)) ?_,ix,mem,re⟩
  intro j used
  obtain ⟨save,pair⟩:∃ save,(j,save)∈sourceControlPairs:=by
    simp only [sourceGeometryPorts,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with h|h|h|h|h|h|h|h <;>subst j <;>
      first | exact ⟨193270,by decide⟩ | exact ⟨193271,by decide⟩ | exact ⟨193272,by decide⟩ | exact ⟨193273,by decide⟩
            | exact ⟨193274,by decide⟩ | exact ⟨193275,by decide⟩ | exact ⟨193276,by decide⟩ | exact ⟨193277,by decide⟩
  exact (ports j save pair).trans (keep j save pair)
end NLARootBatch.LocalTarget
end
