module

public import SpectralRegularisation.Implementation.AdjugateVectorScalarWork

@[expose] public section

noncomputable section
namespace NLAAdjugateVectorFront
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAAdjugateVectorProgram NLAAdjugateVectorCache NLAAdjugateVectorStage NLAAdjugateVectorScalar NLAAdjugateContract

theorem front_execute (k source output : ℕ) (s : MachineState)
 (hp : s.pc=0) (h0 : s.indices 0=k) (h15 : s.indices 15=source) (h16 : s.indices 16=output)
 (hSep : source+2*k*k≤output) :
 ∃ ticks t a,execute vectorProgram ticks s=some t ∧ t.pc=address 3 ∧
 ticks≤1000*(k+1)^5+21 ∧ Result k source output s a ∧
 Cached k output (a.indices 1) (a.indices 2) (a.indices 3) t ∧
 t.memory=a.memory ∧ t.registers 40=a.registers 0 ∧
 (∀ i,55100 ≤ i → t.indices i=s.indices i) ∧
 (∀ i,41 ≤ i → t.registers i=s.registers i) := by
 obtain ⟨ta,u,hea,hha,hta,hR⟩:=NLAAdjugateExecution.adjugateProgram_correct k source output {s with pc:=0} rfl h0 h15 h16 hSep
 let a:=callResult 0 1 u
 have hA:=execute_call 0 1 adjugateKernel (by decide) rfl s u (by simpa [address] using hp) ta hea hha
 change execute vectorProgram (ta+1) s=some a at hA
 have hResult : Result k source output s a:=
  ⟨hR.order,hR.outputBase,hR.outputEnd,hR.workspaceEnd,hR.table,hR.empty,hR.positive,hR.memoryFrame,hR.indexFrame,hR.realFrame⟩
 let b:=assignmentResult 1 2 cacheAssignments a
 have hB:=assignments_execute 1 2 cacheAssignments (by decide) rfl a rfl
 change execute vectorProgram 18 a=some b at hB
 have hCache : Cached k output (a.indices 1) (a.indices 2) (a.indices 3) b := by
  apply cached_transfer k output (a.indices 1) (a.indices 2) (a.indices 3)
   (run cacheAssignments {a with pc:=0}) b
   (cache_ready k output (a.indices 1) (a.indices 2) (a.indices 3) {a with pc:=0}
    hResult.order hResult.outputBase hResult.workspaceEnd rfl rfl rfl)
  intro i hi
  rfl
 obtain ⟨t,he,hpc,hm,hi,hv,hr⟩:=save_execute b rfl
 have hBM : b.memory=a.memory:=assignment_memory 1 2 cacheAssignments a
 have hBR : b.registers=a.registers:=assignment_reals 1 2 cacheAssignments a
 refine ⟨(ta+1)+(18+2),t,a,?_,hpc,by omega,hResult,?_,?_,?_,?_,?_⟩
 · rw [execute_add,hA,Option.bind_some,execute_add,hB,Option.bind_some]
   exact he
 · apply cached_transfer k output (a.indices 1) (a.indices 2) (a.indices 3) b t hCache
   intro i hi'
   exact congrFun hi i
 · funext x
   exact (congrFun hm x).trans (congrFun hBM x)
 · exact hv.trans (congrFun hBR 0)
 · intro i hi'
   exact (congrFun hi i).trans
    ((assignment_high 1 2 cacheAssignments (by simp) a i hi').trans (hResult.indexFrame i (by omega)))
 · intro i hi'
   exact (hr i (by omega)).trans ((congrFun hBR i).trans (hResult.realFrame i (by omega)))

end NLAAdjugateVectorFront
end
