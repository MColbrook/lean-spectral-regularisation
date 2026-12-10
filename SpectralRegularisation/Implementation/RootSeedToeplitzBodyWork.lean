module

public import SpectralRegularisation.Implementation.RootSeedToeplitzHeaderWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedToeplitzMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages NLARootSeedKrylovMachine

structure BodyOutput (initial s f : MachineState) (j : ℕ) : Prop where
  cache : Cache initial f
  counter : f.indices 66006=j+1
  words : ∀i < initial.indices 0-j,
    NLAPolynomialDegree.readComplex f.memory (rowTarget initial j) i=
      NLAPolynomialDegree.readComplex s.memory (initial.indices 15) i
  span : SpanFrame s f (rowTarget initial j) (initial.indices 0-j)
  indices : ∀i,66100 ≤ i → f.indices i=s.indices i
  reals : ∀r,10 ≤ r → f.registers r=s.registers r

theorem body_runs (initial s : MachineState)
    (hSep : initial.indices 15+2*initial.indices 0 ≤ initial.indices 16)
    (hc : Cache initial s) (j : ℕ) (hj : s.indices 66006=j)
    (hjn : j < initial.indices 0) (hpc : s.pc=0) :
    ∃t f, StageRuns bodySources s t f ∧ t ≤ 12*initial.indices 0+26 ∧ BodyOutput initial s f j :=by
  let a:=run rowAssignments s
  obtain ⟨heA,hhA,hpcA⟩:=program_correct rowAssignments s hpc
  obtain ⟨h0A,h15A,h16A,hCounterA⟩:=row_values hc j hj
  have hcA : Cache initial a:=setters_cache hc rowAssignments (by simp)
  have hCopySep : initial.indices 15+2*(initial.indices 0-j) ≤ rowTarget initial j :=by
    unfold rowTarget
    omega
  obtain ⟨tc,c,heC,hhC,htC,hwC,hmC,hfC⟩:=copy_kernel (initial.indices 0-j)
    (initial.indices 15) (rowTarget initial j) (Or.inr hCopySep) {a with pc:=0} rfl h0A h15A h16A
  have hcC : Cache initial c:=(hcA.pc_transfer 0).kernel hfC
  let o:=run advanceAssignments {c with pc:=0}
  obtain ⟨heO,hhO,hpcO⟩:=program_correct advanceAssignments {c with pc:=0} rfl
  have hcO : Cache initial o:=setters_cache (hcC.pc_transfer 0) advanceAssignments (by simp)
  have hNil : StageRuns [] {o with pc:=0} 0 {o with pc:=0}:=⟨rfl,rfl,rfl⟩
  have h3:=prepend_runs heO hhO hNil
  have h2:=prepend_runs heC hhC h3
  have h1:=prepend_runs heA hhA h2
  let ticks:=6+1+tc+1+1+1
  let f:=shiftedFinal bodySources {o with pc:=0}
  have hr : StageRuns bodySources s ticks f :=by
    convert h1 using 1 <;> dsimp [bodySources,ticks,f,shiftedFinal,rowSetupProgram,advanceProgram,rowAssignments,advanceAssignments] <;> ring
  have hEnd:=shiftedFinal_fields bodySources {o with pc:=0}
  have hMem : f.memory=c.memory:=hEnd.1.trans (run_memory advanceAssignments {c with pc:=0})
  have hCounterC : c.indices 66006=j:=(hfC.indices 66006 (by decide)).trans hCounterA
  refine ⟨ticks,f,hr,by dsimp [ticks];omega,?_⟩
  constructor
  · exact hcO.preserved (fun i _ _ => congrFun hEnd.2.2 i)
  · exact (congrFun hEnd.2.2 _).trans ((advance_value (hcC.pc_transfer 0)).trans
      (congrArg (fun x => x+1) hCounterC))
  · intro i hi
    simpa only [hMem,a,run_memory] using hwC i hi
  · intro addr ha
    exact (congrFun hMem addr).trans (by simpa only [a,run_memory] using hmC addr ha)
  · intro i hi
    exact (congrFun hEnd.2.2 i).trans ((setters_high advanceAssignments (by simp) _ i hi).trans
      ((hfC.indices i (by omega)).trans (setters_high rowAssignments (by simp) s i hi)))
  · intro r hr
    exact (congrFun hEnd.2.1 r).trans ((congrFun (run_reals advanceAssignments {c with pc:=0}) r).trans
      ((hfC.reals r hr).trans (congrFun (run_reals rowAssignments s) r)))

end NLARootSeedToeplitzMachine
end
