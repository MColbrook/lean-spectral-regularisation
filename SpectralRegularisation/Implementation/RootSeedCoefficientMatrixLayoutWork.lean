module

public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientMatrixMachine
open DeterministicSpectralRegularisation

theorem inverse_frontier_bound (q R n left right : ℕ) (hq : 2 ≤ q) (hn : 2 ≤ n) :
    NLAUniformGramInverseRoot.workspaceEnd q R n left right ≤
      polynomialFrontier q R n left right := by
  have h := NLARootSeedInverseWorkspace.inverse_workspace_bound q R n left right hq hn
  have hm : NLAUniformGramInverseRootSetup.freshBase n left right ≤
      left+right+4*n*n := by
    unfold NLAUniformGramInverseRootSetup.freshBase
    apply Nat.max_le.mpr
    constructor <;> nlinarith
  exact h.trans (Nat.add_le_add_right hm _)

theorem old_workspace_before_reverse (q R : ℕ) (s : MachineState)
    (hq : 2 ≤ q) (hn : 2 ≤ s.indices 0) :
    NLAUniformGramInverseRoot.workspaceEnd q R (s.indices 0) (s.indices 20) (s.indices 24)
      ≤ reverseBase q R s :=
  inverse_frontier_bound q R (s.indices 0) (s.indices 20) (s.indices 24) hq hn

theorem reverse_before_upper (q R : ℕ) (s : MachineState) :
    reverseBase q R s+2*(s.indices 0+1)=upperBase q R s := rfl

theorem upper_before_product (q R : ℕ) (s : MachineState) :
    upperBase q R s+2*(s.indices 0*s.indices 0)=productBase q R s := rfl

theorem product_before_inverse (q R : ℕ) (s : MachineState) :
    productBase q R s+2*(s.indices 0*s.indices 0)=inverseBase q R s := rfl

theorem inverse_output_before_frontier (q R : ℕ) (s : MachineState) :
    inverseBase q R s+2*(s.indices 0*s.indices 0) ≤ workspaceEnd q R s := by
  unfold workspaceEnd polynomialFrontier
  nlinarith

theorem inverse_workspace_before_frontier (q R : ℕ) (s : MachineState)
    (hq : 2 ≤ q) (hn : 2 ≤ s.indices 0) :
    NLAUniformGramInverseRoot.workspaceEnd q R (s.indices 0)
      (productBase q R s) (inverseBase q R s) ≤ workspaceEnd q R s :=
  inverse_frontier_bound q R (s.indices 0) (productBase q R s) (inverseBase q R s) hq hn

theorem Layout.product_inputs_before {q R : ℕ} {s : MachineState} (h : Layout q R s) :
    s.indices 19+2*s.indices 0*s.indices 0 ≤ productBase q R s ∧
      upperBase q R s+2*s.indices 0*s.indices 0 ≤ productBase q R s := by
  have hfirst := h.krylov_end
  unfold productBase upperBase
  constructor <;> nlinarith

end NLARootSeedCoefficientMatrixMachine
end
