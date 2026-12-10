module

public import SpectralRegularisation.Implementation.RootSeedClipKrylovMathWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedClipKrylov
open DeterministicSpectralRegularisation

theorem Output.middle_matrix {s f : MachineState} (h : Output s f)
    (hL : NLARootSeedKrylovMachine.Layout s) (base : ℕ)
    (hH : s.indices 15+2*(s.indices 0*s.indices 0) ≤ base)
    (hK : base+2*(s.indices 0*s.indices 0) ≤ s.indices 16) :
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) base f.memory=
      NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) base s.memory :=by
  have hW:=hL.kw
  have hX:=hL.wx
  have hY:=hL.xy
  have hf : ∀addr, base ≤ addr → addr < base+2*(s.indices 0*s.indices 0) → f.memory addr=s.memory addr :=by
    intro addr hlo hhi
    exact h.outside addr (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))
  ext row col
  have hFlat:=NLARootSeedKrylovMachine.flat_index_lt (s.indices 0) row.val col.val row.isLt col.isLt
  change NLAPolynomialDegree.readComplex f.memory base (row.val*s.indices 0+col.val)=
    NLAPolynomialDegree.readComplex s.memory base (row.val*s.indices 0+col.val)
  have h0lo : base ≤ base+2*(row.val*s.indices 0+col.val) :=by omega
  have h1lo : base ≤ base+2*(row.val*s.indices 0+col.val)+1 :=by omega
  have h0hi : base+2*(row.val*s.indices 0+col.val) < base+2*(s.indices 0*s.indices 0) :=by omega
  have h1hi : base+2*(row.val*s.indices 0+col.val)+1 < base+2*(s.indices 0*s.indices 0) :=by omega
  simp only [NLAPolynomialDegree.readComplex,hf _ h0lo h0hi,hf _ h1lo h1hi]

end NLARootSeedClipKrylov
end
