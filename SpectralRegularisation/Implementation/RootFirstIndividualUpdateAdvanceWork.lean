module

public import SpectralRegularisation.Implementation.RootFirstIndividualUpdateInputsWork
public import SpectralRegularisation.Implementation.RootFirstIndividualUpdatePairWork

@[expose] public section

/-! Use the physical phase output to advance both B and the proxy with
the same adjusted direction. The conclusions read the two resulting arrays. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootFirstIndividualUpdate
open Matrix DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLAIndividualMatrixVector
  NLARootLocalStagePotential NLAExternalUniformMatrixBackend NLARootFirstIndividualPhase

theorem advance_from_phase {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    {backend : UniformBackend} {n ticks arena Ab A j : ℕ} {A0 : CMatrix n}
    {delta : ℝ} {seedProgram : Program} {p : Parameters}
    {selected directions pencilInput initial a : MachineState} {z : ℂ}
    (h : Result backend n A0 delta seedProgram p selected directions pencilInput initial a ticks arena Ab A j z) :
    ∃ t f,execute (pairProgram sch) t {a with pc:=0}=some f ∧ Halted (pairProgram sch) f ∧
      t≤29+2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(n+1)^2 ∧ f.indices 0=n ∧
      a.indices 31≤f.indices 127205 ∧ f.indices 127205+2*(n*n)≤f.indices 111013 ∧
      f.indices 111013+2*(n*n)≤f.indices 31 ∧
      (∀ i,i < a.indices 31 → f.memory i=a.memory i) ∧
      let B:=readMatrix f.memory (f.indices 127205) n
      let E:=readMatrix f.memory (f.indices 111013) n
      let t0:ℂ:=(p.radius:ℂ)*z
      B=NLARootFirstIndividualPencil.B n initial+t0 • NLARootFirstIndividualPencil.F n initial ∧
      E=t0 • NLARootFirstIndividualPencil.F n initial ∧
      B-E=NLARootFirstIndividualPencil.B n initial ∧ B.charpoly.Separable ∧
      (9/10:ℝ)*‖(NLARootFirstIndividualPencil.B n initial).charpoly.discr‖ ≤ ‖B.charpoly.discr‖ ∧
      ∀ i : Fin n,¬B.charpoly.IsRoot (NLARootLiteralFirstSelection.nodes n pencilInput i) := by
  have hn:=h.prior.parameters.1
  subst n
  obtain ⟨esp,ez,us,vs,dir,bval⟩:=phase_inputs h
  obtain ⟨t,f,ex,halt,clock,dim,lo,mid,hi,low,_,_,mat,proxy⟩:=pair_call sch hq {a with pc:=0} rfl
    h.dimension h.reference.b_span esp us vs
  change readMatrix f.memory (f.indices 127205) p.n=NLARootFirstIndividualPencil.B p.n a+
    (⟨a.registers 127040,a.registers 127041⟩:ℂ) • NLARootFirstIndividualPencil.F p.n a at mat
  change readMatrix f.memory (f.indices 111013) p.n=readMatrix a.memory (a.indices 118000) p.n+
    (⟨a.registers 127040,a.registers 127041⟩:ℂ) • NLARootFirstIndividualPencil.F p.n a at proxy
  rw [h.scalar,dir,bval] at mat
  rw [h.scalar,dir,ez,zero_add] at proxy
  refine ⟨t,f,ex,halt,clock,dim,lo,mid,hi,low,mat,proxy,?_,?_,?_,?_⟩
  · rw [mat,proxy,add_sub_cancel_right]
  · rw [mat];exact selected_simple h
  · rw [mat]
    exact discriminant_retained h
  · intro i
    rw [mat]
    exact source_avoids h i

end NLARootFirstIndividualUpdate
end
