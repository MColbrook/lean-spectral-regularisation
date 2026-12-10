module

public import SpectralRegularisation.Implementation.RootFirstIndividualPhysicalSpectrumWork

@[expose] public section

/-! The phase pencil already wrote the conjugate of the ordinary left
coordinate vector. Transport its actual complex words, together with the
right coordinates and their nonzero certificates, to the phase endpoint. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLAExternalUniformMatrixBackend
  NLARootFirstIndividualGain NLAIndividualMatrixVector NLARootFirstIndividualUpdate

theorem phase_coordinate_inputs {be : UniformBackend} {p : Parameters} {ticks arena Ab A j : ℕ}
    {A0 : CMatrix p.n} {δ : ℝ} {seed : Program} {sel dirs pi ini out : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPhase.Result be p.n A0 δ seed p sel dirs pi ini out ticks arena Ab A j z) :
    let ref:=dirPencil h.prior.prior.direction.reference
    let row:=readVector p.n dirs.memory (dirs.indices 110015)
    out.indices 110012+2*p.n ≤ out.indices 31 ∧ out.indices 126020+2*p.n ≤ out.indices 31 ∧
      readVector p.n out.memory (out.indices 110012)=ref.W.mulVec ref.u ∧
      readVector p.n out.memory (out.indices 126020)=(fun i=>star (Matrix.vecMul row ref.X i)) ∧
      ∀ i : Fin p.n,readVector p.n out.memory (out.indices 110012) i≠0 ∧
        readVector p.n out.memory (out.indices 126020) i≠0 := by
  intro ref row
  let pp:=h.prior
  let pen:=pp.prior
  let history:=pen.direction
  obtain ⟨_,_,_,_,_,sp,left,right,_⟩:=NLARootFirstIndividualCall.called_certificate _ _ _ _ _ _ _ _ history pen.called
  have a (slot : ℕ) (hk : slot∈[110010,110011,110012,110013,110014,110015]) :
      readVector p.n out.memory (out.indices slot)=readVector p.n dirs.memory (dirs.indices slot) :=
    (h.direction_words _ hk).2.trans ((pp.direction_words _ hk).2.trans (pen.direction_words _ hk).2)
  have ul : readVector p.n out.memory (out.indices 110012)=ref.W.mulVec ref.u :=(a _ (by decide)).trans left
  have endC : ini.indices 126020+2*p.n ≤ ini.indices 31:=by
    rw [pp.conjugate_pointer,pp.frontier]
    exact (NLAFFTClientReferenceCauchyPencilPairLayout.base_ge p.n 0 (NLARootFirstIndividualPencil.arena p.n (pi.indices 31))).trans
      (NLAFFTClientReferenceCauchyPencilPairLayout.scratch_ge_base p.n (NLARootFirstIndividualPencil.coefficientBase p.n (pi.indices 31)))
  have ci:=h.indices 126020 (by decide) (Or.inl (by decide))
  have mem:=NLAIndividualAllocatedDirectionsState.vector_prefix p.n (ini.indices 126020) (ini.indices 31)
    ini.memory out.memory endC (fun i hi=>h.memory i (Or.inl hi))
  have right0 (i : Fin p.n) : NLAPolynomialDegree.readComplex pi.memory (pi.indices 110013) i.val=Matrix.vecMul row ref.X i:=
    congrFun ((pen.direction_words 110013 (by decide)).2.trans right) i
  have vr : readVector p.n out.memory (out.indices 126020)=(fun i=>star (Matrix.vecMul row ref.X i)):=by
    rw [ci,mem]
    funext i
    exact (pp.conjugate_words i).trans (congrArg star (right0 i))
  refine ⟨?_,by rw [ci,h.frontier];exact endC,ul,vr,?_⟩
  · rw [(h.direction_words 110012 (by decide)).1,h.frontier]
    exact NLARootFirstIndividualPhase.direction_spans pp 110012 (by decide)
  · intro i
    obtain ⟨n1,n2⟩:=pp.coordinates_nonzero i
    refine ⟨?_,?_⟩
    · rw [(h.direction_words 110012 (by decide)).2,(pp.direction_words 110012 (by decide)).2]
      exact n1
    · rw [vr]
      change star (Matrix.vecMul row ref.X i)≠0
      rw [←right0 i]
      simpa using n2

end NLARootIndividualReference
end
