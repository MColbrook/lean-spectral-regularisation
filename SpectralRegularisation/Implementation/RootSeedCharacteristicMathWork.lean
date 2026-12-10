module

public import SpectralRegularisation.Implementation.RootSeedCharacteristicTransportWork
public import SpectralRegularisation.Implementation.RootSeedCharacteristicSolveWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCharacteristicMachine
open DeterministicSpectralRegularisation

theorem seed_charpoly {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedBasisMachine.Output q R s f pairs) :
    Matrix.charpoly (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 23) f.memory)=
      Matrix.charpoly (NLARootSeedInitializedMachine.reducedH s pairs) :=by
  rw [h.perturbation,Matrix.charpoly_mul_comm,←mul_assoc,h.transform_left_inverse,one_mul]

theorem seed_coefficient_vector {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedBasisMachine.Output q R s f pairs) :
    (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 24) f.memory).mulVec
        (NLARootSeedBasisMachine.vectorWords (s.indices 0) (s.indices 22) f.memory)=
      fun i : Fin (s.indices 0) =>
        -(Matrix.charpoly (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0)
          (s.indices 23) f.memory)).coeff i.val :=by
  let H:=NLARootSeedInitializedMachine.reducedH s pairs
  let K:=NLARootSeedKrylov.krylovMatrix H
  let T:=NLARootSeedHessenbergPair.traceRight pairs
  let M:=NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 24) f.memory
  let a : Fin (s.indices 0) → ℂ:=fun i => (Matrix.charpoly H).coeff i.val
  have hQ : M*(T*K)=1 :=by
    rw [←h.basis]
    exact h.inverse_left
  have hLeft : (M*T)*K=1 :=by simpa only [mul_assoc] using hQ
  have hLeftExplicit : (M*T)*NLARootSeedKrylov.krylovMatrix H=1 :=hLeft
  have hCH:=NLARootSeedCharacteristicSolve.charpoly_krylov_relation H
  have hApply:=congrArg (fun v : Fin (s.indices 0) → ℂ => (M*T).mulVec v) hCH
  have hSum : (M*T).mulVec (NLARootSeedKrylov.krylovVector H (s.indices 0))+a=0 :=by
    simpa only [Matrix.mulVec_add,Matrix.mulVec_mulVec,hLeftExplicit,Matrix.one_mulVec,Matrix.mulVec_zero] using hApply
  have hSolve : (M*T).mulVec (NLARootSeedKrylov.krylovVector H (s.indices 0))=-a :=
    eq_neg_of_add_eq_zero_left hSum
  rw [h.last_vector,Matrix.mulVec_mulVec]
  change (M*T).mulVec (NLARootSeedKrylov.krylovVector H (s.indices 0))=_
  rw [hSolve,seed_charpoly h]
  rfl

end NLARootSeedCharacteristicMachine
end
