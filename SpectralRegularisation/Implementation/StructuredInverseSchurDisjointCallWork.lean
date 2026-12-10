module

public import SpectralRegularisation.Implementation.StructuredInverseSchurSetupWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseSchurDisjointCall
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStructuredInverseSchurProgram NLAStructuredInverseSchurSetup

/-- A concrete fixed argument list followed by the complete disjoint-node
materializer. Its execution/cost are derived from the checked kernel, while
the caller supplies only ordinary register/layout facts and the original
mathematical displacement relation. -/
theorem disjoint_call {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (args : List Assignment) (td : NLAThinNodeMaterializeProgram.Data)
    (d : Data) (s : MachineState) (h : Caches d s)
    (hRaw : NLAThinNodeMaterializeProgram.Inputs td (run args {s with pc := 0}))
    (hArgsFrame : ∀ i, 4200 ≤ i → (run args {s with pc := 0}).indices i = s.indices i)
    (hSeparated : NLAThinNodeMaterializeProgram.OutputSeparated td)
    (hApart : NLAThinNodeMaterializeProgram.NodesApart td s.memory)
    (M : Matrix (Fin td.n) (Fin td.n) ℂ)
    (hDisp : Matrix.diagonal (fun i : Fin td.n => NLANodewiseQuotient.complexWord s.memory (td.a+2*i.val))*M-
      M*Matrix.diagonal (fun j : Fin td.n => NLANodewiseQuotient.complexWord s.memory (td.b+2*j.val)) =
        readRect s.memory td.u td.n td.w*readRect s.memory td.v td.w td.n) :
    ∃ ticks final, ChainExecution [program args,NLAThinNodeMaterializeProgram.materializeProgram scheme] s ticks final ∧
      ticks ≤ NLAThinNodeMaterializeProgram.materializeClock q R td+args.length+2 ∧
      readRect final.memory td.output td.n td.n = M ∧ Caches d final ∧
      (∀ x, (x < td.output ∨ td.output+2*td.n*td.n ≤ x) →
        (x < NLAThinNodeMaterializeProgram.freshBase td ∨
          NLAThinNodeMaterializeThinCall.workspaceEnd q R td ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 4200 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  let ready := run args {s with pc := 0}
  have hSource : NLAThinNodeMaterializeProgram.Inputs td {ready with pc := 0} :=
    ⟨hRaw.n_eq,hRaw.w_eq,hRaw.u_eq,hRaw.v_eq,hRaw.a_eq,hRaw.b_eq,hRaw.output_eq⟩
  have hmArgs : ready.memory = s.memory := run_memory _ _
  have hrArgs : ready.registers = s.registers := run_reals _ _
  have hApartSource : NLAThinNodeMaterializeProgram.NodesApart td ready.memory := by rw [hmArgs];exact hApart
  have hDispSource : Matrix.diagonal (fun i : Fin td.n => NLANodewiseQuotient.complexWord ready.memory (td.a+2*i.val))*M-
      M*Matrix.diagonal (fun j : Fin td.n => NLANodewiseQuotient.complexWord ready.memory (td.b+2*j.val)) =
        readRect ready.memory td.u td.n td.w*readRect ready.memory td.v td.w td.n := by rw [hmArgs];exact hDisp
  obtain ⟨t,final,he,hh,hpc,ht,hValue,hOldCache,hm,hi,hr⟩ :=
    NLAThinNodeMaterializeClient.materializeProgram_displacement_correct scheme hq td {ready with pc := 0}
      rfl hSource hSeparated hApartSource M hDispSource
  refine ⟨args.length+t+2,final,
    NLAStructuredProductKernelCalls.arguments_kernel_trace args _ s final t he hh,by omega,hValue,
    Caches.transfer d h (by intro i hlo hhi;exact (hi i (by omega)).trans (hArgsFrame i hlo)),?_,?_,?_⟩
  · intro x ho hw;exact (hm x ho hw).trans (congrFun hmArgs x)
  · intro i hi';exact (hi i (by omega)).trans (hArgsFrame i hi')
  · intro i hi';exact (hr i hi').trans (congrFun hrArgs i)

end NLAStructuredInverseSchurDisjointCall
