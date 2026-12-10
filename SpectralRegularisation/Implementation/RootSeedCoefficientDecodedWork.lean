module

public import SpectralRegularisation.Implementation.RootSeedCoefficientAllocatedExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientMatrixMachine
open DeterministicSpectralRegularisation NLARootSeedKrylovWordBridge NLARootSeedKrylov
open NLAPolynomialDegree

theorem krylov_resize (m n K H : ℕ) (hmn : m=n) (memory : ℕ → ℝ)
    (h : matrixWords m K memory=krylovMatrix (matrixWords m H memory)) :
    matrixWords n K memory=krylovMatrix (matrixWords n H memory) := by
  subst n
  exact h

theorem charpoly_resize (m n base : ℕ) (hmn : m=n) (memory : ℕ → ℝ) :
    (matrixWords m base memory).charpoly=(matrixWords n base memory).charpoly := by
  subst n
  rfl

theorem decoded_basis_krylov {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedBasisMachine.Output q R s f pairs) :
    matrixWords (f.indices 0) (f.indices 19) f.memory=
      krylovMatrix (matrixWords (f.indices 0) (f.indices 16) f.memory) := by
  rw [h.kbase,h.hbase]
  apply krylov_resize (s.indices 0) (f.indices 0) (s.indices 19) (s.indices 16) h.count.symm
  rw [h.krylov,h.hmatrix]

theorem decoded_basis_charpoly {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedBasisMachine.Output q R s f pairs) :
    (matrixWords (f.indices 0) (f.indices 23) f.memory).charpoly=
      (matrixWords (f.indices 0) (f.indices 16) f.memory).charpoly := by
  rw [h.bbase,h.hbase]
  have hOriginal := NLARootSeedCharacteristicMachine.seed_charpoly h
  have hH := congrArg Matrix.charpoly h.hmatrix
  calc
    _=(matrixWords (s.indices 0) (s.indices 23) f.memory).charpoly :=
      charpoly_resize _ _ _ h.count _
    _=(matrixWords (s.indices 0) (s.indices 16) f.memory).charpoly :=
      hOriginal.trans hH.symm
    _=_ := (charpoly_resize _ _ _ h.count _).symm

theorem characteristic_coefficients_decoded {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedCharacteristicMachine.Output q R s f pairs) :
    ∀ j, j ≤ f.indices 0 → readComplex f.memory (f.indices 26) j=
      (matrixWords (f.indices 0) (f.indices 16) f.memory).charpoly.coeff j := by
  have h0 := (characteristic_pointer_values h).1
  have h23 : f.indices 23=s.indices 23 :=
    h.seed.bbase.trans (NLARootSeedCharacteristicMachine.capture_low s 23 (by decide))
  have hB : (matrixWords (s.indices 0) (s.indices 23) f.memory).charpoly=
      (matrixWords (f.indices 0) (f.indices 23) f.memory).charpoly := by
    rw [h23]
    exact charpoly_resize _ _ _ h0.symm _
  intro j hj
  calc
    _=(matrixWords (s.indices 0) (s.indices 23) f.memory).charpoly.coeff j :=
      h.coefficients j (by omega)
    _=(matrixWords (f.indices 0) (f.indices 23) f.memory).charpoly.coeff j :=
      congrArg (fun p : Polynomial ℂ => p.coeff j) hB
    _=_ := congrArg (fun p : Polynomial ℂ => p.coeff j) (decoded_basis_charpoly h.seed)

theorem characteristic_krylov_decoded {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedCharacteristicMachine.Output q R s f pairs) :
    matrixWords (f.indices 0) (f.indices 19) f.memory=
      krylovMatrix (matrixWords (f.indices 0) (f.indices 16) f.memory) :=
  decoded_basis_krylov h.seed

theorem characteristic_krylov_unit {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedCharacteristicMachine.Output q R s f pairs) :
    IsUnit (krylovMatrix (matrixWords (f.indices 0) (f.indices 16) f.memory)) := by
  rw [←characteristic_krylov_decoded h]
  exact characteristic_krylov_isUnit h

end NLARootSeedCoefficientMatrixMachine
end
