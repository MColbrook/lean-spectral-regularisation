module

public import SpectralRegularisation.Implementation.RootAssemblyMomentOriginalCofactorMatrixWork
public import SpectralRegularisation.Implementation.RootAssemblyGrowingRectangularAdjointWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAResolventTrueVectors NLARootGeneralCandidate
  NLARootBatch.ReferenceTransport NLARootBatch.Gather NLARootBatch.FactoredPerturbation NLAFFTClientCauchyDenseCanonicalData
def targetAdjointArgs:List Assignment:=[.literal 187419 0,.add 184100 180000 187419,
  .add 184101 181211 187419,.add 184102 113712 187419]
def targetCofPointer (left:Bool):List Assignment:=[.literal 187419 0,.add 187416 (if left then 184103 else 113711) 187419]
def orientTargets:Bool→Program
  | false=>program (targetCofPointer false)
  | true=>sequenceProgram (program targetAdjointArgs) (sequenceProgram freshAdjoint (program (targetCofPointer true)))

theorem orient_actual_cofactors {n r l:ℕ} (D:SourceData n r l) (z:Fin n→ℂ) (pick:Selected D z)
    (side:Bool) (a:MachineState) (pc:a.pc=0) (dim:a.indices 180000=n) (sources:AbsoluteAdjugateSources D z pick a):
    let w:=numeratorWidth side r l
    ∃ t f,execute (orientTargets side) t a=some f ∧ Halted (orientTargets side) f ∧ t≤80*(n+1)*(w+1)+30 ∧
      f.indices 187416+2*(w*n)≤f.indices 31 ∧ a.indices 31≤f.indices 31 ∧
      rawMatrix f.memory (f.indices 187416) w n=originalCofactorMatrix side D z pick ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      (∀ i:ℕ, 185000 ≤ i → i≠187416 → i≠187419 → f.indices i=a.indices i) ∧
      f.indices 132780=a.indices 132780 ∧ f.indices 132853=a.indices 132853 ∧ f.indices 132854=a.indices 132854:=by
  obtain ⟨right,left⟩:=original_cofactor_matrix_reads sources
  cases side
  · intro w
    obtain ⟨ex,hf,_⟩:=program_correct (targetCofPointer false) a pc
    let f:=run (targetCofPointer false) a
    have ptr:f.indices 187416=a.indices 113711:=by simp [f,run,targetCofPointer,applyAssignment,destination,value]
    have keep(i:ℕ)(nz:i≠187416)(ne:i≠187419):f.indices i=a.indices i:=by
      apply run_index_outside;intro x hx eq
      have out:i∉(targetCofPointer false).map destination:=by simp [targetCofPointer,destination,nz,ne]
      exact out (List.mem_map.mpr ⟨x,hx,eq.symm⟩)
    have fm:f.memory=a.memory:=run_memory _ _
    have ft:=keep 31 (by decide) (by decide)
    refine ⟨2,f,ex,hf,by omega,?_,ft.ge,?_,fun x _=>congrFun fm x,fun i _=>keep i,
      keep _ (by decide) (by decide),keep _ (by decide) (by decide),keep _ (by decide) (by decide)⟩
    · rw [ptr,ft];exact sources.rawR
    · rw [ptr,fm];exact right
  · intro w
    obtain ⟨e,h,_⟩:=program_correct targetAdjointArgs a pc
    let c:MachineState:={run targetAdjointArgs a with pc:=0}
    have N:c.indices 184100=n ∧ c.indices 184101=l ∧ c.indices 184102=a.indices 113712 ∧ c.indices 31=a.indices 31:=by
      simp [c,run,targetAdjointArgs,applyAssignment,destination,value,dim,sources.leftWidth]
    obtain ⟨rows,cols,src,ct⟩:=N
    have ci(i:ℕ)(out:i∉targetAdjointArgs.map destination):c.indices i=a.indices i:=by
      change (run targetAdjointArgs a).indices i=a.indices i
      apply run_index_outside;intro x hx eq;exact out (List.mem_map.mpr ⟨x,hx,eq.symm⟩)
    obtain ⟨u,g,adj,ha,clock,bp,top,data,old,idx⟩:=fresh_adjoint c rfl (by rw [rows,cols,src,ct];exact sources.rawL)
    simp only [rows,cols,ct] at clock bp top
    let d:MachineState:={g with pc:=0}
    obtain ⟨publish,hp,_⟩:=program_correct (targetCofPointer true) d rfl
    let f:=run (targetCofPointer true) d
    have fm:f.memory=g.memory:=run_memory _ _
    have cm:c.memory=a.memory:=run_memory targetAdjointArgs a
    have fp:f.indices 187416=g.indices 184103:=by simp [f,d,run,targetCofPointer,applyAssignment,destination,value]
    have fi(i:ℕ)(nz:i≠187416)(ne:i≠187419):f.indices i=g.indices i:=by
      apply run_index_outside;intro x hx eq
      have out:i∉(targetCofPointer true).map destination:=by simp [targetCofPointer,destination,nz,ne]
      exact out (List.mem_map.mpr ⟨x,hx,eq.symm⟩)
    have ft:f.indices 31=adjointEnd (a.indices 31) n l:=(fi _ (by decide) (by decide)).trans top
    have reg(i:ℕ)(hi : 120000 ≤ i)(n1:i≠187416)(n2:i≠187419)(no:i∉adjointArgs.map destination)(no2:i∉targetAdjointArgs.map destination):f.indices i=a.indices i:=
      (fi i n1 n2).trans ((idx i hi no).trans (ci i no2))
    refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ e h (execute_sequence _ _ _ _ _ _ _ adj ha publish),
      halted_sequence _ _ _ (halted_sequence _ _ _ hp),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · change 4+1+(u+1+2)≤80*(n+1)*(l+1)+30
      unfold NLALocalIterationLowAdjointProgram.clock NLALocalIterationLowAdjointProgram.bodyBound at clock
      nlinarith
    · change f.indices 187416+2*(l*n)≤f.indices 31;rw [fp,bp,ft];unfold adjointEnd;ring_nf;exact le_rfl
    · change a.indices 31≤f.indices 31;rw [ft];unfold adjointEnd adjointDest;omega
    · change rawMatrix f.memory (f.indices 187416) l n=_
      rw [fm,fp];rw [rows,cols,src,cm] at data;exact data.trans left
    · intro x hx;exact (congrFun fm x).trans ((old x (ct ▸ hx)).trans (congrFun cm x))
    · intro i hi a b;exact reg i (by omega) a b (by simp [adjointArgs,destination];omega) (by simp [targetAdjointArgs,destination];omega)
    · change f.indices 132780=a.indices 132780;exact reg 132780 (by decide) (by decide) (by decide) (by decide) (by decide)
    · change f.indices 132853=a.indices 132853;exact reg 132853 (by decide) (by decide) (by decide) (by decide) (by decide)
    · change f.indices 132854=a.indices 132854;exact reg 132854 (by decide) (by decide) (by decide) (by decide) (by decide)
end NLARootBatch.MomentConstruction
end
