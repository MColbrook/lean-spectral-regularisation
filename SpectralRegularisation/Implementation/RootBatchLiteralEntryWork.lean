module

public import SpectralRegularisation.Implementation.RootBatchEntryRootsWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionEndpointWork

@[expose] public section

/-! One fixed program takes the literal matrix input, executes the complete
reference selection, then executes the old-pole and matched-root calls on
flag 2. The three other outcomes return the unchanged selection memory. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLAResolventTrueVectors
  NLARootInitialReferenceController NLARootOldPoleInitialRuntimeProgram NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator

def literalEntry {q R : ℕ} (seed : Program) (sch : NLAFixedRankMatrix.Scheme q R) :=
  sequenceProgram (NLARootLiteralFirstSelection.program seed) (entryRootsProgram sch)

theorem literal_first_batch_entry {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) :
    ∃ (seed : Program) (K : ℝ),0<K ∧ ∀ (n : ℕ) (A : CMatrix n) (delta : ℝ),
      2≤n → 0<delta → delta<1/2 → ‖A‖≤1 →
      ∃ (a c : ℕ) (sel f : MachineState) (p : Parameters),
        execute (NLARootLiteralFirstSelection.program seed) a (initialState n A delta)=some sel ∧
        Halted (NLARootLiteralFirstSelection.program seed) sel ∧ NLARootLiteralFirstSelection.Result n A delta seed p sel ∧
        (a:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 ∧
        execute (literalEntry seed sch) (a+1+c) (initialState n A delta)=some f ∧ Halted (literalEntry seed sch) f ∧
        (sel.indices 120190≠2 → f.memory=sel.memory ∧ f.registers=sel.registers ∧ c≤4) ∧
        (sel.indices 120190=2 → ∃ (t u : ℕ) (starter : MachineState) (D : SourceData n 1 1),
          c=4+(t+1+u) ∧ t≤(NLARootOldPoleOuterProduct.coefficient q R+3000)*(n+1)^2 ∧
          (u:ℝ)≤NLARootAdoptionRoot.timeBudget {starter with pc:=0} ∧
          NLARootOldPoleInitialRuntime.Result q R (gateState sel 0) starter ∧
          SourceWords n f D ∧ D.H=H p ∧ ‖D.B-A‖<delta/3 ∧
          8*NLARootOldPoleReferenceDistance.paperG0 n delta≤‖D.B.charpoly.discr‖ ∧
          f.indices 0=n ∧ f.indices 1=1 ∧ NLARootLiteralInitialRoots.Spans n f ∧
          (∀ i,i<sel.indices 31 → f.memory i=sel.memory i) ∧
          let z : Fin n→ℂ:=fun i=>NLAPolynomialDegree.readComplex f.memory (f.indices 96081) i.val
          (∀ i,‖z i-D.μ i‖≤eta p*D.H⁻¹^(100*n)) ∧ Function.Injective z ∧
            (∀ i j,z i≠D.eigenvals j)) := by
  obtain ⟨seed,code,K,eq,hK,first⟩:=NLARootLiteralFirstSelection.exists_verified_literal_first_selection
  refine ⟨seed,K,hK,?_⟩
  intro n A delta hn hd hu ha
  obtain ⟨a,nt,sel,p,es,hs,res,_,_,rate⟩:=first n A delta hn hd hu ha
  rw [eq] at es hs
  let sp:=NLARootLiteralFirstSelection.program seed
  by_cases fl : sel.indices 120190=2
  · obtain ⟨t,u,starter,f,D,ed,hh,tm,te,ib,words,dh,err,disc,dim,one,span,pre,math⟩:=
      entry_roots sch hq res ha fl
    have run:=execute_sequence sp (entryRootsProgram sch) (initialState n A delta) sel f a _ es hs ed
    exact ⟨a,_,sel,relocateState sp.length f,p,es,hs,res,rate,run,halted_sequence _ _ _ hh,
      fun nf=>(nf fl).elim,fun _=>⟨t,u,starter,D,rfl,tm,te,ib,words,dh,err,disc,dim,one,span,pre,math⟩⟩
  · let stop:=gateState sel (batchStop (entryRootBody sch))
    let ticks:=if sel.indices 120190<2 then 3 else 4
    obtain ⟨ed,hh⟩:=batch_gate_skip (entryRootBody sch) sel fl
    have run:=execute_sequence sp (entryRootsProgram sch) (initialState n A delta) sel stop a ticks es hs ed
    refine ⟨a,ticks,sel,relocateState sp.length stop,p,es,hs,res,rate,run,halted_sequence _ _ _ hh,
      fun _=>⟨rfl,rfl,?_⟩,fun use=>(fl use).elim⟩
    simp only [ticks];split_ifs <;> decide

end NLARootBatch
end
