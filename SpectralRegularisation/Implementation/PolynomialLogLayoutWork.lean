module

public import SpectralRegularisation.Implementation.PolynomialLogProgramWork

@[expose] public section

noncomputable section
namespace NLAPolynomialLogLayout
open DeterministicSpectralRegularisation

def derivativeBase (k P B : ℕ) : ℕ := B+P*(67*k+10)
def padBase (k P B : ℕ) : ℕ := derivativeBase k P B+2*P
def productBase (k P B : ℕ) : ℕ := padBase k P B+2*P
def workspaceEnd (k P B : ℕ) : ℕ := productBase k P B+4*P+NLAToomRootExecution.scratchWords k P

theorem reciprocal_end_eq_derivativeBase (k P B : ℕ) :
    B+10*P+NLAToomRootExecution.scratchWords k P=derivativeBase k P B := by
  dsimp [NLAToomRootExecution.scratchWords,derivativeBase]
  ring

theorem workspaceEnd_eq (k P B : ℕ) : workspaceEnd k P B=B+(134*k+18)*P := by
  dsimp [workspaceEnd,productBase,padBase,derivativeBase,NLAToomRootExecution.scratchWords]
  ring

theorem layout_order (k P B : ℕ) :
    B+2*P≤derivativeBase k P B ∧ derivativeBase k P B+2*(P-1)≤padBase k P B ∧
    padBase k P B+2*P=productBase k P B ∧ B+4*P≤productBase k P B := by
  dsimp [derivativeBase,padBase,productBase]
  constructor
  · nlinarith
  constructor
  · omega
  constructor
  · rfl
  · nlinarith

theorem integration_separated (k P B output N : ℕ) (hN : 0<N) (hBefore : output+2*N≤B) :
    output+2*((N-1)+1)≤productBase k P B := by
  have hOrder := (layout_order k P B).2.2.2
  have hCount : N-1+1=N := Nat.sub_add_cancel hN
  rw [hCount]
  omega

end NLAPolynomialLogLayout
