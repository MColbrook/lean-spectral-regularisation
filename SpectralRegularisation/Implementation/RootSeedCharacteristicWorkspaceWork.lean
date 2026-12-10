module

public import SpectralRegularisation.Implementation.RootSeedBasisExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCharacteristicMachine
open DeterministicSpectralRegularisation

def coefficientBase (s : MachineState) : ℕ :=s.indices 24+2*(s.indices 0*s.indices 0)
def tableBase (s : MachineState) : ℕ :=coefficientBase s+2*s.indices 0

theorem fresh_eq (s : MachineState) (hL : NLARootSeedBasisMachine.Layout s) :
    NLAUniformGramInverseRootSetup.freshBase (s.indices 0) (s.indices 20) (s.indices 24)=
      coefficientBase s :=by
  have hw:=hL.matrix_before_c (s.indices 20) (by simp)
  simp only [NLAUniformGramInverseRootSetup.freshBase,coefficientBase,Nat.mul_assoc]
  apply max_eq_right
  omega

theorem matrix_workspace_output_le (q R n a b out : ℕ) :
    out ≤ NLAUniformMatrixRoot.workspaceEnd q R n a b out :=by
  have hRaw : out+2*n*n ≤ NLAMatrixRootSetup.rawEnd n a b out:=Nat.le_max_right _ _
  unfold NLAUniformMatrixRoot.workspaceEnd
  omega

theorem inverse_workspace_min (q R n a out : ℕ) :
    NLAUniformGramInverseRootSetup.freshBase n a out+
        6*(2^(Nat.clog 2 n))*(2^(Nat.clog 2 n)) ≤
      NLAUniformGramInverseRoot.workspaceEnd q R n a out :=by
  have h:=matrix_workspace_output_le q R (2^(Nat.clog 2 n))
    (NLAUniformGramInverseRootSetup.transposeBase n (2^(Nat.clog 2 n)) a out)
    (NLAUniformGramInverseRootSetup.freshBase n a out)
    (NLAUniformGramInverseRootSetup.gramBase n (2^(Nat.clog 2 n)) a out)
  exact h.trans (Nat.le_max_left _ _)

theorem scratch_capacity (q R : ℕ) (s : MachineState) (hL : NLARootSeedBasisMachine.Layout s) :
    tableBase s+2*(s.indices 0+1) ≤
      NLAUniformGramInverseRoot.workspaceEnd q R (s.indices 0) (s.indices 20) (s.indices 24) :=by
  let n:=s.indices 0
  let m:=2^(Nat.clog 2 n)
  have hn : 2 ≤ n:=hL.count
  have hPad : n ≤ m:=Nat.le_pow_clog (by decide) n
  have hSquare:=Nat.mul_le_mul_left n hn
  have hPadSquare:=Nat.mul_le_mul hPad hPad
  have hOffset : 4*n+2 ≤ 6*m*m :=by nlinarith
  have hFresh:=fresh_eq s hL
  have hMin:=inverse_workspace_min q R n (s.indices 20) (s.indices 24)
  change coefficientBase s+2*n+2*(n+1) ≤ _
  calc
    _ ≤ coefficientBase s+6*m*m :=by omega
    _=NLAUniformGramInverseRootSetup.freshBase n (s.indices 20) (s.indices 24)+6*m*m :=by rw [hFresh]
    _ ≤ _ :=hMin

theorem scratch_outside (q R : ℕ) (s : MachineState) (hL : NLARootSeedBasisMachine.Layout s)
    (addr : ℕ)
    (hScratch : addr < NLAUniformGramInverseRootSetup.freshBase (s.indices 0) (s.indices 20) (s.indices 24) ∨
      NLAUniformGramInverseRoot.workspaceEnd q R (s.indices 0) (s.indices 20) (s.indices 24) ≤ addr) :
    (addr < coefficientBase s ∨ coefficientBase s+2*s.indices 0 ≤ addr) ∧
      (addr < tableBase s ∨ tableBase s+2*(s.indices 0+1) ≤ addr) :=by
  have hFresh:=fresh_eq s hL
  have hCap:=scratch_capacity q R s hL
  rw [hFresh] at hScratch
  unfold tableBase at hCap ⊢
  rcases hScratch with ha|ha
  · exact ⟨Or.inl ha,Or.inl (by omega)⟩
  · exact ⟨Or.inr (by omega),Or.inr (by omega)⟩

end NLARootSeedCharacteristicMachine
end
