module

public import SpectralRegularisation.Implementation.RootBatchCountedGatherInputWork
public import SpectralRegularisation.Implementation.RootBatchGatherSourceSignsWork
public import SpectralRegularisation.Implementation.RootBatchGuardedGatherSignsWork

@[expose] public section

/-! Run the count-controlled sign computation on the freshly updated
cofactor scores, with no external row-panel or positivity certificate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8000
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator
open
  NLAResolventVectorAccuracy NLABalancedRecoveryStageSequence

def Signed {n : ℕ} (p : Parameters) (D : SourceData n 1 1) (z : Fin n→ℂ)
    (a f : MachineState) (ticks : ℕ) : Prop :=
  ∃ (dim : a.indices 0=n) (len : (selectedRows a).length=a.indices 107700) (k : ℕ) (logic : MachineState),
    ticks≤1+8*n+(3424*n+33)*a.indices 107700+33 ∧
    NLAMemoryBaseCompiler.CoreRel 110900 110901 (a.indices 31) logic f ∧
    (∀ x,x<a.indices 31→f.memory x=a.memory x) ∧
    (∀ i,4*M p<candidateRatio D z (rankOnePick D z) (Fin.cast dim (actualLabel a i len))) ∧
    ComputedSignDirections true (fun _ : Fin (a.indices 107700)=>(1:ℝ))
      (fun j i=>sourceLeft D (z (Fin.cast dim (actualLabel a i len))) 0 0 j)
      (fun j i=>sourceRight D (z (Fin.cast dim (actualLabel a i len))) 0 j 0) logic.memory k

theorem signs_from_count {n : ℕ} (p : Parameters) (D : SourceData n 1 1) (z : Fin n→ℂ)
    (a : MachineState) (s : GatherInput p D z a) (one : 1≤a.indices 107700)
    (go : a.indices 107700<a.indices 114013) :
    ∃ (ticks : ℕ) (f : MachineState),execute conditionalSigns ticks {a with pc:=0}=some f ∧
      Halted conditionalSigns f ∧ Signed p D z a f ticks := by
  have dim:=s.dim
  subst n
  let b:={a with pc:=0}
  have T : 0≤M p:=by unfold M;positivity [p.radius_positive]
  have ratio (i : Fin (a.indices 0)) : 0≤candidateRatio D z (rankOnePick D z) i:=by
    have gap:=(NLASpectralBounds.nearestGap_positive_attained_minimum z s.injective i (NLASpectralBounds.fin_has_other_index D.dimension i)).1
    unfold candidateRatio;positivity
  have full : a.indices 107700≤(markedLabels (candidateRatio D z (rankOnePick D z)) (M p)).length:=s.count ▸ go.le
  obtain ⟨len,k,t,logic,f,ex,h,ct,rel,early,marked,sigs⟩:=gather_source_signs b rfl D z (M p)
    {s.rows with} one s.scoreSpan s.threshold T ratio s.scores full s.nz
  obtain ⟨joined,done⟩:=enter_signs go ex h
  refine ⟨_,_,joined,done,rfl,len,k,logic,?_,⟨rel.registers,rel.indices,rel.base_value,rel.memory⟩,early,marked,sigs⟩
  change t≤8*a.indices 0+(3424*a.indices 0+33)*a.indices 107700+33 at ct
  omega

def countedSigns {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) := sequenceProgram (countedEntry sch) conditionalSigns

theorem first_batch_signed {n q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    {A : CMatrix n} {delta : ℝ} {p : Parameters} {seed : Program} {sel : MachineState}
    (hs : NLARootLiteralFirstSelection.Result n A delta seed p sel) (ha : ‖A‖≤1) (flag : sel.indices 120190=2) :
    ∃ (t u : ℕ) (a f : MachineState) (D : SourceData n 1 1) (z : Fin n→ℂ),
      execute (countedSigns sch) (t+1+u) {sel with pc:=0}=some f ∧ Halted (countedSigns sch) f ∧
      Counted sch A delta p sel a t ∧ GatherInput p D z a ∧ D.H=H p ∧ ‖D.B-A‖<delta/3 ∧
      (a.indices 114013≤a.indices 107700 → u=1 ∧ f.memory=a.memory ∧ f.indices=a.indices ∧ f.registers=a.registers) ∧
      (a.indices 107700<a.indices 114013 → Signed p D z a f u) := by
  obtain ⟨t,a,D,z,ex,h,cnt,s,hH,err⟩:=entry_gather_input sch hq hs ha flag
  by_cases go : a.indices 107700<a.indices 114013
  · have one : 1≤a.indices 107700:=by rw [s.m,←hs.parameter_n,←hs.parameter_depth];exact (paperM_bounds p).1
    obtain ⟨u,last,run,halt,data⟩:=signs_from_count p D z a s one go
    refine ⟨t,u,a,_,D,z,execute_sequence _ _ _ _ _ _ _ ex h run,halted_sequence _ _ _ halt,
      cnt,s,hH,err,fun no=>(Nat.not_lt_of_ge no go).elim,?_⟩
    intro _
    obtain ⟨dim,len,k,logic,ub,rel,early,marked,sigs⟩:=data
    exact ⟨dim,len,k,logic,ub,⟨rel.registers,rel.indices,rel.base_value,rel.memory⟩,early,marked,sigs⟩
  · obtain ⟨skip,hh⟩:=skip_signs a (by omega)
    refine ⟨t,1,a,_,D,z,execute_sequence _ _ _ _ _ _ _ ex h skip,halted_sequence _ _ _ hh,
      cnt,s,hH,err,?_,fun yes=>(go yes).elim⟩
    intro _
    dsimp only [relocateState];exact ⟨rfl,rfl,rfl,rfl⟩

end NLARootBatch.Gather
end
