module

public import SpectralRegularisation.Implementation.LocalIterationPolynomialJetProgramWork

@[expose] public section

/-! Pure bounds for the already executed jet layouts, reused with
attribution from the multipoint allocation proof. These bounds expose
source/output separation for the following rational consumer. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationPolynomialJetLayout
open NLALocalIterationPolynomialJetProgram
open NLAFFTClientPolynomialMultipointLayout NLAPolynomialProductTreeLayout
open NLAFFTClientMultipointAllocationResult

theorem multipoint_bounds (k N m B : ℕ) :
    B ≤ outputBase k m B ∧ outputBase k m B+2*m ≤ compactFront k m B ∧
      compactFront k m B ≤ arenaEnd k N m B := by
  refine ⟨?_,?_,?_⟩
  · unfold outputBase remainderBase treeEnd levelBase
    omega
  · unfold outputBase compactFront workspace
    rw [remainderBase_succ]
    have h:=Nat.le_pow_clog (by decide : 1 < 2) m
    omega
  · unfold arenaEnd workspaceEnd
    omega

theorem jet_bounds (N m B : ℕ) :
    B ≤ firstEnd N m B ∧ firstEnd N m B ≤ finalEnd N m B ∧
      valueBase N m B+2*m ≤ firstEnd N m B ∧
      derivativeBase N m B+2*m ≤ finalEnd N m B := by
  obtain ⟨ha,hb,hc⟩:=multipoint_bounds 32 N m (derivativeEnd N B)
  obtain ⟨hd,he,hf⟩:=multipoint_bounds 32 (N-1) m (firstEnd N m B)
  have hB : B ≤ derivativeEnd N B:=by unfold derivativeEnd;omega
  have hDF : derivativeEnd N B ≤ firstEnd N m B:=ha.trans ((by omega :
    outputBase 32 m (derivativeEnd N B) ≤ compactFront 32 m (derivativeEnd N B)).trans hc)
  have hEF : firstEnd N m B ≤ finalEnd N m B:=hd.trans ((by omega :
    outputBase 32 m (firstEnd N m B) ≤ compactFront 32 m (firstEnd N m B)).trans hf)
  exact ⟨hB.trans hDF,hEF,hb.trans hc,he.trans hf⟩

end NLALocalIterationPolynomialJetLayout
end
