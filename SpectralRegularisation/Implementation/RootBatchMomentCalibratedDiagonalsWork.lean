module

public import SpectralRegularisation.Implementation.RootBatchMomentAllSingletonDiagonalsWork
public import SpectralRegularisation.Implementation.RootBatchMomentSingletonScalesWork
public import SpectralRegularisation.Implementation.RootBatchMomentSingletonErrorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def calibratedSingletonDiagonals := sequenceProgram setSingletonDiagonalScale allSingletonDiagonals
/-- Set the measured mesh factor and execute the entire singleton diagonal
pass. The only accuracy input is the actual original integer Gram-bank error. -/
theorem calibrated_singleton_diagonals (a : MachineState) (pc : a.pc=0) (k : ℕ)
    (dimension : a.indices 192407=k) (room : a.indices 192530+2*k^2≤a.indices 192100)
    (G : Fin k→Fin k→ℂ) (ε : ℝ) (ε0 : 0≤ε)
    (grid : ∀ i:Fin k,‖((32*a.registers 187464:ℝ):ℂ)*
      NLAPolynomialDegree.readComplex a.memory (a.indices 192530) (i.val*k+i.val)-G i i‖≤2*ε) :
    ∃ t f,execute calibratedSingletonDiagonals t a=some f ∧ Halted calibratedSingletonDiagonals f ∧
      t≤25*k+6 ∧ f.indices 31=a.indices 31 ∧
      (∀ i:Fin k,‖NLAPolynomialDegree.readComplex f.memory (singletonDiagonalAddressFor a i.val) 0-G i i‖≤128*(k:ℝ)^2*ε) ∧
      (∀ x,(∀ i,i<k → x≠singletonDiagonalAddressFor a i ∧ x≠singletonDiagonalAddressFor a i+1) → f.memory x=a.memory x) ∧
      (∀ z,singletonDiagonalIndexPrivate (some z)=false → f.indices z=a.indices z) ∧
      (∀ z,singletonDiagonalRealPrivate (some z)=false → z≠192520 → z≠192521 → f.registers z=a.registers z) := by
  obtain ⟨scale,hs,factor,_,_⟩:=set_singleton_diagonal_scale a pc
  let b:={afterSingletonDiagonalScale a with pc:=0}
  obtain ⟨u,g,scan,hg,cost,done,front⟩:=write_all_singleton_diagonals b rfl k dimension room
  let f:=relocateState setSingletonDiagonalScale.length g
  refine ⟨2+1+u,f,execute_sequence _ _ _ _ _ _ _ scale hs scan,halted_sequence _ _ _ hg,
    by omega,front,?_,?_,?_,?_⟩
  · intro i
    have value:=done.done i.val i.isLt
    have same : NLAPolynomialDegree.readComplex f.memory (singletonDiagonalAddressFor a i.val) 0=
        ((32*a.registers 187464:ℝ):ℂ)*NLAPolynomialDegree.readComplex a.memory (a.indices 192530) (i.val*k+i.val) := by
      simpa [f,relocateState,b,afterSingletonDiagonalScale,singletonDiagonalAddressFor] using value
    rw [same]
    exact singleton_diagonal_error i _ _ ε ε0 (grid i)
  · intro x away
    exact done.unchanged x away
  · intro z outside
    exact done.indices z outside
  · intro z outside h0 h1
    have old:=done.registers z outside
    simpa only [f,relocateState,b,afterSingletonDiagonalScale,Function.update_of_ne h0,Function.update_of_ne h1] using old
#print axioms calibrated_singleton_diagonals
end NLARootBatch.MomentConstruction
end
