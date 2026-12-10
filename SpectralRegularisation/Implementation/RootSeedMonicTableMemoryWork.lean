module

public import SpectralRegularisation.Implementation.RootSeedMonicTableProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedMonicTableMachine
open DeterministicSpectralRegularisation

theorem writePair_at (memory : ℕ → ℝ) (base j : ℕ) (z : ℂ) :
    NLAPolynomialDegree.readComplex (writePair memory (base+2*j) z) base j=z :=by
  simp [writePair,NLAPolynomialDegree.readComplex,Function.update_apply]

theorem writePair_before (memory : ℕ → ℝ) (base i j : ℕ) (z : ℂ) (hij : i < j) :
    NLAPolynomialDegree.readComplex (writePair memory (base+2*j) z) base i=
      NLAPolynomialDegree.readComplex memory base i :=by
  have hne : i ≠ j:=Nat.ne_of_lt hij
  have h00 : base+2*i ≠ base+2*j:=by omega
  have h01 : base+2*i ≠ base+2*j+1:=by omega
  have h10 : base+2*i+1 ≠ base+2*j:=by omega
  have h11 : base+2*i+1 ≠ base+2*j+1:=by omega
  simp [writePair,NLAPolynomialDegree.readComplex,Function.update_apply,h00,h01,h10,h11,hne]

theorem writePair_outside (memory : ℕ → ℝ) (address : ℕ) (z : ℂ) (addr : ℕ)
    (ha : addr < address ∨ address+2 ≤ addr) :
    writePair memory address z addr=memory addr :=by
  have h0 : addr ≠ address:=by omega
  have h1 : addr ≠ address+1:=by omega
  simp [writePair,Function.update_apply,h0,h1]

end NLARootSeedMonicTableMachine
end
