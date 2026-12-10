module

public import SpectralRegularisation.Implementation.RootGeneralInverseArgsWork
public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryAdoptionInputsWork
public import SpectralRegularisation.Implementation.SourceYInverseRootWork

@[expose] public section

/-! Execute the Gram-based structured inverse on the transformed matrix.
The original inverse provider is reused with its real-node and exact
displacement premises derived from the physical inputs. Both inverse
identities concern the original stored matrix. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralInverse
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLAFFTClientCauchyDenseCanonicalData NLARootInitialCandidateFrames NLAAuxiliaryCauchyNodes
  NLARootGeneralAuxiliaryProduct NLASourceStructuredGramAlgebra NLASourceAuxiliaryNodeValues

def inverseCall {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  sequenceProgram (NLANaturalIndexCode.program inverseArgs) (NLASourceYInverseProgram.inverseProgram scheme)

theorem inverse_call {q R n r y left right anchor : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (s : MachineState) (pc : s.pc=0) (n_eq : bank s 0=n) (width : bank s 32=r+2)
    (aY : bank s 20=y) (aL : bank s 30=left) (aR : bank s 24=right) (aA : bank s 31=anchor)
    (unit : IsUnit (rawMatrix s.memory y n n))
    (disp : diagonal (shiftedNodes 8)*rawMatrix s.memory y n n-rawMatrix s.memory y n n*diagonal (shiftedNodes 12)=
      rawMatrix s.memory left n (r+2)*rawMatrix s.memory right (r+2) n) :
    ∃ ticks f,execute (inverseCall scheme) ticks s=some f ∧ Halted (inverseCall scheme) f ∧
      ticks ≤ 8+NLASourceYInverseProgram.clock q R n (r+2) y left right anchor ∧
      rawMatrix f.memory y n n*rawMatrix s.memory y n n=1 ∧
      rawMatrix s.memory y n n*rawMatrix f.memory y n n=1 ∧
      (∀ x, x < NLASourceGramLayout.base n (r+2) y left right anchor →
        (x < anchor ∨ anchor+2*n*n ≤ x) → (x < y ∨ y+2*n*n ≤ x) → f.memory x=s.memory x) ∧
      (∀ i, 9300 ≤ i → f.indices i=s.indices i) ∧ (∀ i, 10 ≤ i → f.registers i=s.registers i) := by
  let b:=run inverseArgs s
  let b0:={b with pc:=0}
  have eqm : b0.memory=s.memory := run_memory inverseArgs s
  have args:=inverse_arg_values s
  rw [n_eq,width,aY,aL,aR,aA] at args
  have inputs : NLASourceGramLayout.Inputs n (r+2) y left right anchor b0 :=
    ⟨args.order,args.width,args.y_eq,args.u_eq,args.v_eq,args.anchor_eq⟩
  have hu : IsUnit (NLARectangularCropRoot.readRect b0.memory y n n) := by
    rw [eqm,←raw_readRect];exact unit
  have hd : diagonal (realNodes (auxiliary n 8))*NLARectangularCropRoot.readRect b0.memory y n n-
      NLARectangularCropRoot.readRect b0.memory y n n*diagonal (realNodes (auxiliary n 12))=
      NLARectangularCropRoot.readRect b0.memory left n (r+2)*NLARectangularCropRoot.readRect b0.memory right (r+2) n := by
    simp only [eqm,←raw_readRect]
    exact disp
  obtain ⟨v,f,ex,hh,_,ct,h1,h2,_,hm,hi,hr⟩:=NLASourceYInverseRoot.inverseProgram_correct
    scheme hq n (r+2) y left right anchor (by omega) b0 rfl inputs hu hd
  obtain ⟨eb,hb,_⟩:=NLANaturalIndexCode.program_correct inverseArgs s pc
  have all:=execute_sequence (NLANaturalIndexCode.program inverseArgs) (NLASourceYInverseProgram.inverseProgram scheme)
    s b f 7 v eb hb ex
  refine ⟨_,_,all,halted_sequence _ _ _ hh,by omega,?_,?_,?_,?_,?_⟩
  · change rawMatrix f.memory y n n*rawMatrix s.memory y n n=1
    simpa only [eqm,raw_readRect] using h1
  · change rawMatrix s.memory y n n*rawMatrix f.memory y n n=1
    simpa only [eqm,raw_readRect] using h2
  · intro x hx ha hy
    exact (hm x hx ha hy).trans (congrFun eqm x)
  · intro i h
    exact (hi i h).trans (inverse_arg_frame s i (by omega))
  · intro i h
    exact (hr i h).trans (congrFun (run_reals inverseArgs s) i)

end NLARootGeneralInverse
end
