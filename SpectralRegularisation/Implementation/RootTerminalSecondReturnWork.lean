module

public import SpectralRegularisation.Implementation.RootTerminalRescanWork
public import SpectralRegularisation.Implementation.RootCorrectAfterReselectionWork

@[expose] public section

/-! A literal input reaches the materialized terminal reference, then the
actual second count. Zero in that count yields the seven paper conclusions
for the physical eigensystem that was scanned. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 1800
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLARootGeneralGenerator NLARootRecurrentSelector
  NLARootSelectorParameters NLABalancedRecoveryStageSequence NLARootReferenceContinuation
  NLARootIndividualReference NLARootLiteralFirstSelection NLARootTerminalExecution NLARootTerminalPhase
open scoped Matrix.Norms.L2Operator

theorem terminal_rescan_guarded_reference {p : Parameters} {A B E : CMatrix p.n} {b ready f : MachineState}
    (h : TerminalRescan p A B E b ready f) (k : ℕ) : TerminalRescan p A B E {b with pc:=k} ready f :=
  {h with installed:=terminal_return_frame h.installed rfl (fun _ _ _ _=>rfl)}

theorem terminal_zero_correct {p : Parameters} {A B E : CMatrix p.n} {b ready f : MachineState}
    (h : TerminalRescan p A B E b ready f) (zero : f.indices 114013=0) :
    CorrectOutput A p.delta ((2:ℝ)^100) ⟨physicalB p.n b-A,physicalValues p.n b,physicalX p.n b,physicalW p.n b⟩ := by
  let m:=h.installed.materialized
  exact correct_after_zero_count _ _ _ _ _ h.output h.dimension h.threshold
    (h.installed.perturbation.trans (by linarith only [p.delta_positive])) h.installed.norm.le
    m.left_inverse m.right_inverse m.diagonalization m.injective h.scores zero

theorem literal_terminal_second_return :
    ∃ (q R : ℕ) (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) (seed first full : Program) (K C : ℝ),
      0<K ∧ 0<C ∧ 2≤q ∧ first=NLARootLiteralFirstSelection.program seed ∧ full=sequenceProgram first (rescanProgram sch be) ∧
      ∀ (n : ℕ) (A : CMatrix n) (δ : ℝ), 2≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
      ∃ (st : ℕ) (s : MachineState) (p : Parameters) (same : p.n=n),
        p.delta=δ ∧ execute first st (initialState n A δ)=some s ∧ Halted first s ∧
        Result n A δ seed p s ∧ (st:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12 ∧
        (s.indices 120190=3 →
          ∃ (u v : ℕ) (dir b ready out : MachineState) (i : Fin p.n) (Ab bud : ℕ) (z : ℂ),
            execute (sequenceProgram first (guarded (referenceProgram sch be))) (st+1+u) (initialState n A δ)=some b ∧
            execute full (st+1+(u+1+v)) (initialState n A δ)=some out ∧ Halted full out ∧
            (u:ℝ)≤firstReferenceCost q R be C n p.L (s.indices 31) Ab bud+11 ∧
            v≤10+1000*(n+1)^2+1000*((n+1)^2+(n+1)*(NLAIndividualReferenceSelector.depth ready+1)) ∧
            (1≤Ab ∧ Ab≤2 ∧ bud≤2*Ab) ∧ Directions p.n s dir i ∧
            let A0:=same.symm ▸ A
            TerminalRescan p A0 (NLARootFirstIndividualPencil.B p.n dir)
              (((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir) b ready out ∧
            (out.indices 114013=0 →
              CorrectOutput A0 δ ((2:ℝ)^100) ⟨physicalB p.n b-A0,physicalValues p.n b,physicalX p.n b,physicalW p.n b⟩)) := by
  obtain ⟨q,R,sch,C,hq,_,_,hC,adopt⟩:=uniform_retained_adoption
  obtain ⟨be⟩:=exists_uniform_backend_below_238
  obtain ⟨seed,first,K,eqp,hK,all⟩:=exists_verified_literal_first_selection
  refine ⟨q,R,sch,be,seed,first,sequenceProgram first (rescanProgram sch be),K,C,hK,hC,hq,eqp,rfl,?_⟩
  intro n A δ hn normA hp hu
  obtain ⟨st,_,s,p,ex,halt,res,_,_,cost⟩:=all n A δ hn hp hu normA
  have dim:=res.parameter_n
  subst n
  refine ⟨st,s,p,rfl,res.parameter_delta,ex,halt,res,cost,?_⟩
  intro flag
  obtain ⟨u,v,dir,b,r,f,i,Ab,bud,z,eb,_,ef,hf,cu,cv,budget,d,post⟩:=terminal_rescan sch hq be adopt p res flag normA
  have one:=execute_sequence _ _ _ _ _ _ _ ex halt eb
  have two:=execute_sequence _ _ _ _ _ _ _ ex halt ef
  let b':=relocateState first.length b
  let f':=relocateState first.length f
  have final : TerminalRescan p A (NLARootFirstIndividualPencil.B p.n dir)
      (((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir) b' r f':=
    terminal_rescan_pc (terminal_rescan_guarded_reference post _) _
  refine ⟨u,v,dir,b',r,f',i,Ab,bud,z,one,two,halted_sequence _ _ _ hf,cu,cv,budget,d,final,?_⟩
  intro zero
  rw [←res.parameter_delta]
  exact terminal_zero_correct final zero
end NLARootTerminalContinuation
end
