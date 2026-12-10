module

public import SpectralRegularisation.Implementation.RootBatchEntryRootsWork

@[expose] public section

/-! Expose the internal branch trace and old-node injectivity for the next charged call. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLAResolventTrueVectors
  NLARootInitialReferenceController NLARootOldPoleInitialRuntimeProgram
  NLABalancedRecoveryStageSequence NLAPolynomialDegree
open scoped Matrix.Norms.L2Operator

theorem entry_roots_trace {n q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    {A : CMatrix n} {delta : ℝ} {seed : Program} {p : Parameters} {s : MachineState}
    (sel : NLARootLiteralFirstSelection.Result n A delta seed p s) (hA : ‖A‖≤1) (flag : s.indices 120190=2) :
    ∃ (t u : ℕ) (starter f : MachineState) (D : SourceData n 1 1),
      execute (entryRootsProgram sch) (4+(t+1+u)) {s with pc:=0}=some f ∧ Halted (entryRootsProgram sch) f ∧
      t≤(NLARootOldPoleOuterProduct.coefficient q R+3000)*(n+1)^2 ∧
      (u:ℝ)≤NLARootAdoptionRoot.timeBudget {starter with pc:=0} ∧
      NLARootOldPoleInitialRuntime.Result q R (gateState s 0) starter ∧
      SourceWords n f D ∧ D.H=H p ∧ ‖D.B-A‖<delta/3 ∧
      8*NLARootOldPoleReferenceDistance.paperG0 n delta≤‖D.B.charpoly.discr‖ ∧
      f.indices 0=n ∧ f.indices 1=1 ∧ NLARootLiteralInitialRoots.Spans n f ∧
      (∀ i,i<s.indices 31 → f.memory i=s.memory i) ∧ f.registers 106180=p.radius ∧
      f.indices 107700=paperM n 0 ∧ Function.Injective D.eigenvals ∧
      (∃ body,execute (entryRootBody sch) (t+1+u) (gateState s 0)=some body ∧ Halted (entryRootBody sch) body ∧ f=relocateState 4 body) ∧
      let z : Fin n→ℂ:=fun i=>NLAPolynomialDegree.readComplex f.memory (f.indices 96081) i.val
      (∀ i,‖z i-D.μ i‖ ≤ eta p*D.H⁻¹^(100*n)) ∧ (∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*n)) ∧ Function.Injective z ∧ (∀ i j,z i≠D.eigenvals j) := by
  obtain ⟨t,b,Ds,_,_,tb,ib,geo,words,Hs,err,disc,pre,dim,one,_,oi,g,eg,hg,bg⟩:=starter_called sch hq sel hA flag
  have L : b.indices 91010=p.L:=(ib.high_indices 91010 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    ((gate_index s 0 91010 (by decide) (by decide)).trans sel.parameter_L.symm)
  obtain ⟨u,e,D,ee,he,_,root,_,ub,w2,db,dh,_,_,_,fine,acc,zinj,away⟩:=
    NLARootAdoptionMatchedSource.matched_roots b dim Ds words geo p sel.parameter_n L Hs
  obtain ⟨wf,nf,of1,grow⟩:=NLARootAdoptionRootFrames.source_words dim one geo D w2 root
  have span:=NLARootAdoptionRootFrames.source_spans dim one geo root
  have ee' : execute NLARootAdoptionRoot.rootProgram u {g with pc:=0}=some e:=by simpa only [bg,relocateState] using ee
  let half:=relocateState (initialRuntimeProgram sch).length e
  have run:=execute_sequence (initialRuntimeProgram sch) NLARootAdoptionRoot.rootProgram (gateState s 0) g e t u eg hg ee'
  have halt:=halted_sequence (initialRuntimeProgram sch) NLARootAdoptionRoot.rootProgram e he
  obtain ⟨r,h⟩:=batch_gate_exec flag run halt
  have saved : ∀ i,i<s.indices 31 → e.memory i=s.memory i:=by
    intro i hi
    have bb : s.indices 31≤b.indices 31:=by
      rw [ib.frontier]
      unfold NLARootOldPoleInitialRuntime.arenaEnd
      simp only [gate_index s 0 31 (by decide) (by decide)]
      omega
    exact (NLARootAdoptionRootFrames.memory_prefix root i (hi.trans_le bb)).trans (pre i hi)
  refine ⟨t,u,b,relocateState 4 half,D,r,h,tb,ub,ib,wf,dh.trans Hs,db ▸ err,db ▸ disc,nf,of1,
    span,saved,?_,?_,?_,⟨half,run,halt,rfl⟩,fine,acc,zinj,away⟩
  · exact (NLARootAdoptionRootFrames.reals root 106180 (by decide) (by decide)).trans (ib.incoming_radius.trans sel.parameter_radius.symm)
  · exact (NLARootAdoptionRootFrames.high_indices root 107700 (by decide)).trans ((ib.high_indices 107700 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((gate_index s 0 107700 (by decide) (by decide)).trans sel.m_value))
  · rw [w2.2.2.2.1,←words.2.2.2.1]
    exact oi

end NLARootBatch
end
