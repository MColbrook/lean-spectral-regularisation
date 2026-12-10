module


public import SpectralRegularisation.Implementation.RootAssemblyBasisFileCoreWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
namespace NLARootAssemblyBasisFile
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootAssemblyBasisWrite

/-- Place all 32 working squares after the stored Y and Z products, leaving
the vector margin required by the retained-column gather. -/
def fileBase (n y:ℕ):=y+4*(n*n)+2*n
def fileArgs : List Assignment := [
  .literal 150190 2,.literal 150191 4,.mul 150192 150082 150082,
  .mul 150193 150190 150082,.mul 150194 150190 150192,.add 150197 150194 150193,
  .mul 150195 150191 150192,.add 150196 150136 150195,.add 150200 150196 150193] ++
  (List.range 31).map (fun i => Assignment.add (150201+i) (150200+i) 150197)

theorem allocate_file (s:MachineState):
    let n:=s.indices 150082
    let base:=fileBase n (s.indices 150136)
    let f:=run fileArgs {s with pc:=0}
    execute (program fileArgs) 40 {s with pc:=0}=some f ∧ Halted (program fileArgs) f ∧
    Layout n base f ∧ f.memory=s.memory ∧ f.registers=s.registers ∧
    (∀ i,i<150190 ∨ 150231< i → f.indices i=s.indices i):=by
  intro n base f
  have cfg:=program_correct fileArgs {s with pc:=0} rfl
  have frame (i:ℕ) (hi:i<150190 ∨ 150231< i):f.indices i=s.indices i:=by
    apply run_index_outside
    simp [fileArgs,destination,List.range_succ,List.map_append]
    omega
  have len:fileArgs.length=40:=rfl
  refine ⟨len ▸ cfg.1,cfg.2.1,⟨frame _ (Or.inl (by decide)),?_⟩,run_memory _ _,run_reals _ _,frame⟩
  intro i
  fin_cases i <;>
    simp [f,n,base,fileBase,fileArgs,run,applyAssignment,destination,value,key,slot,pitch,List.range_succ,List.map_append] <;> ring

end NLARootAssemblyBasisFile
end
