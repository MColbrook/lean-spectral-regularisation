module

public import SpectralRegularisation.Implementation.RootInstalledArrayViewsWork
public import SpectralRegularisation.Implementation.RootIndividualPackedSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLAMatrixMemoryRefinement
  NLARootIndividualCoordinateCall NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator

theorem packed_updated_pair {n : ℕ} {tr f : MachineState} {T E : CMatrix n} (cl : Columns n {tr with pc:=0} f)
    (s1 : tr.indices 127205+2*(n*n)≤tr.indices 111013) (s2 : tr.indices 111013+2*(n*n)≤tr.indices 31)
    (wT : readMatrix f.memory (f.indices 127205) n=T) (wE : readMatrix tr.memory (tr.indices 111013) n=E) :
    let a:=packed f
    a.indices 127205+2*n*n≤a.indices 31 ∧ a.indices 111013+2*n*n≤a.indices 31 ∧
    rawMatrix a.memory (a.indices 127205) n n=T ∧ rawMatrix a.memory (a.indices 111013) n n=E :=by
  intro a
  obtain ⟨wp,_,_⟩:=preserved f n {tr with pc:=0} cl
  have en : a.indices 31=tr.indices 31+2*n+2*n+4:=(packed_words f).2.2.2.2.2.2.2.2.2.2.1.trans cl.ending
  have pT : f.indices 127205=tr.indices 127205:=cl.high _ (by decide) (Or.inl (by decide))
  have pE : f.indices 111013=tr.indices 111013:=cl.high _ (by decide) (Or.inl (by decide))
  have t : a.indices 127205=f.indices 127205:=packed_high _ _ (by decide) (by decide)
  have e : a.indices 111013=f.indices 111013:=packed_high _ _ (by decide) (by decide)
  have spanT : f.indices 127205+2*(n*n)≤tr.indices 31+2*n+2*n:=by rw [pT];omega
  have spanE : f.indices 111013+2*(n*n)≤tr.indices 31+2*n+2*n:=by rw [pE];omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [t,pT,en,Nat.mul_assoc];omega
  · rw [e,pE,en,Nat.mul_assoc];omega
  · rw [←NLARootInstalledArrayViews.matrix_words,t,NLAIndividualAllocatedDirectionsState.matrix_prefix n _ _ _ _ spanT wp,wT]
  · rw [←NLARootInstalledArrayViews.matrix_words,e,NLAIndividualAllocatedDirectionsState.matrix_prefix n _ _ _ _ spanE wp,pE,
      NLAIndividualAllocatedDirectionsState.matrix_prefix n _ _ _ _ s2 (fun i hi=>cl.memory i (Or.inl hi)),wE]
end NLARootIndividualReference
end
