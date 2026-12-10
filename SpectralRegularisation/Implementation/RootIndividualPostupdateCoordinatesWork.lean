module

public import SpectralRegularisation.Implementation.RootIndividualPhaseCoordinatesWork
public import SpectralRegularisation.Implementation.RootFirstIndividualUpdateAdvanceWork

@[expose] public section

/-! Read the first reference coordinates after both physical rank-one
updates. Their high pointers and their full complex tables survive. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLAIndividualMatrixVector NLARootFirstIndividualGain
  NLARootFirstIndividualUpdate NLAMatrixMemoryRefinement

theorem coordinate_postupdate {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    {be : UniformBackend} {p : Parameters} {ticks arena Ab A j : ℕ}
    {A0 : CMatrix p.n} {δ : ℝ} {seed : Program} {sel dirs pi ini a : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPhase.Result be p.n A0 δ seed p sel dirs pi ini a ticks arena Ab A j z) :
    ∃ t f,execute (pairProgram sch) t {a with pc:=0}=some f ∧ Halted (pairProgram sch) f ∧
      t≤29+2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(p.n+1)^2 ∧ f.indices 0=p.n ∧
      f.indices 110012+2*p.n ≤ f.indices 31 ∧ f.indices 126020+2*p.n ≤ f.indices 31 ∧
      readVector p.n f.memory (f.indices 110012)=readVector p.n a.memory (a.indices 110012) ∧
      readVector p.n f.memory (f.indices 126020)=readVector p.n a.memory (a.indices 126020) ∧
      (∀ i,10 ≤ i → f.registers i=a.registers i) ∧ (∀ i,i < a.indices 31 → f.memory i=a.memory i) ∧
      (∀ i,90000 ≤ i → (i < 111000 ∨ 112000 ≤ i) → (i < 127201 ∨ 127205 < i) → f.indices i=a.indices i) ∧
      f.indices 127205+2*(p.n*p.n) ≤ f.indices 111013 ∧ f.indices 111013+2*(p.n*p.n) ≤ f.indices 31 ∧
      readMatrix f.memory (f.indices 127205) p.n=NLARootFirstIndividualPencil.B p.n ini+
        ((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n ini ∧
      readMatrix f.memory (f.indices 111013) p.n=((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n ini := by
  obtain ⟨esp,ez,us,vs,dir,bval⟩:=phase_inputs h
  obtain ⟨t,f,ex,halt,clock,dim,lo,mid,hi,low,ind,regs,mat,proxy⟩:=pair_call sch hq {a with pc:=0} rfl
    h.dimension h.reference.b_span esp us vs
  obtain ⟨xs,ys,_⟩:=phase_coordinate_inputs h
  have left : f.indices 110012=a.indices 110012:=ind _ (by decide) (Or.inl (by decide)) (Or.inl (by decide))
  have right : f.indices 126020=a.indices 126020:=ind _ (by decide) (Or.inr (by decide)) (Or.inl (by decide))
  have grow : a.indices 31 ≤ f.indices 31:=by change a.indices 31 ≤ _ at lo;omega
  refine ⟨t,f,ex,halt,clock,dim,by rw [left];exact xs.trans grow,by rw [right];exact ys.trans grow,?_,?_,
    regs,low,ind,mid,hi,?_,?_⟩
  · rw [left];exact NLAIndividualAllocatedDirectionsState.vector_prefix _ _ _ _ _ xs low
  · rw [right];exact NLAIndividualAllocatedDirectionsState.vector_prefix _ _ _ _ _ ys low
  · change _=NLARootFirstIndividualPencil.B p.n a+(⟨a.registers 127040,a.registers 127041⟩:ℂ) •
      NLARootFirstIndividualPencil.F p.n a at mat
    rwa [h.scalar,dir,bval] at mat
  · change _=readMatrix a.memory (a.indices 118000) p.n+(⟨a.registers 127040,a.registers 127041⟩:ℂ) •
      NLARootFirstIndividualPencil.F p.n a at proxy
    rwa [h.scalar,dir,ez,zero_add] at proxy

end NLARootIndividualReference
end
