module

public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixSetupWork
public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixUnitWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientMatrixMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

structure ForeignFrame (initial f : MachineState) : Prop where
  indices : ∀ i, 66600 ≤ i → f.indices i=initial.indices i
  reals : ∀ r, 10 ≤ r → f.registers r=initial.registers r

theorem ForeignFrame.trans {a b c : MachineState}
    (h : ForeignFrame a b) (g : ForeignFrame b c) : ForeignFrame a c :=
  ⟨fun i hi => (g.indices i hi).trans (h.indices i hi),
   fun i hi => (g.reals i hi).trans (h.reals i hi)⟩

theorem ForeignFrame.pc_transfer {a b : MachineState} (h : ForeignFrame a b) (pc : ℕ) :
    ForeignFrame a {b with pc:=pc} := ⟨h.indices,h.reals⟩

theorem setters_foreign (q R : ℕ) (args : List Assignment)
    (hArgs : args ∈ [captureAssignments q R,capacityAssignments,upperAssignments,
      productAssignments,inverseAssignments,restoreAssignments]) (s : MachineState) :
    ForeignFrame s (run args s) :=
  ⟨fun i hi => setters_high q R args hArgs s i hi,
   fun i _ => congrFun (run_reals args s) i⟩

structure LocalData (q R : ℕ) (initial f : MachineState) (last : ℕ) : Prop where
  allocated : Allocated q R initial f
  upper_values : ∀ row, row < initial.indices 0 → ∀ col, col < initial.indices 0 →
    NLAPolynomialDegree.readComplex f.memory (upperBase q R initial) (initial.indices 0*row+col)=
      if row ≤ col then NLAPolynomialDegree.readComplex initial.memory (initial.indices 26)
        (initial.indices 0+row-col) else 0
  upper_unit : IsUnit (NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0)
    (upperBase q R initial) f.memory)
  outside : ∀ addr, addr < reverseBase q R initial ∨ last ≤ addr → f.memory addr=initial.memory addr
  foreign : ForeignFrame initial f

structure ProductData (q R : ℕ) (initial f : MachineState)
    extends LocalData q R initial f (inverseBase q R initial) : Prop where
  product : NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (productBase q R initial)
    f.memory=NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (initial.indices 19)
      initial.memory*NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0)
        (upperBase q R initial) f.memory
  product_unit : IsUnit (NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0)
    (productBase q R initial) f.memory)

structure InverseData (q R : ℕ) (initial f : MachineState)
    extends LocalData q R initial f (workspaceEnd q R initial) : Prop where
  product : NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (productBase q R initial)
    f.memory=NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (initial.indices 19)
      initial.memory*NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0)
        (upperBase q R initial) f.memory
  inverse_left : NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (inverseBase q R initial)
    f.memory*NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0)
      (productBase q R initial) f.memory=1
  inverse_right : NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (productBase q R initial)
    f.memory*NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0)
      (inverseBase q R initial) f.memory=1

theorem upper_values_transfer (q R : ℕ) (initial a b : MachineState)
    (hM : NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (upperBase q R initial)
      b.memory=NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0)
        (upperBase q R initial) a.memory)
    (hV : ∀ row, row < initial.indices 0 → ∀ col, col < initial.indices 0 →
      NLAPolynomialDegree.readComplex a.memory (upperBase q R initial) (initial.indices 0*row+col)=
        if row ≤ col then NLAPolynomialDegree.readComplex initial.memory (initial.indices 26)
          (initial.indices 0+row-col) else 0) :
    ∀ row, row < initial.indices 0 → ∀ col, col < initial.indices 0 →
      NLAPolynomialDegree.readComplex b.memory (upperBase q R initial) (initial.indices 0*row+col)=
        if row ≤ col then NLAPolynomialDegree.readComplex initial.memory (initial.indices 26)
          (initial.indices 0+row-col) else 0 := by
  intro row hr col hc
  have he := congrFun (congrFun hM ⟨row,hr⟩) ⟨col,hc⟩
  change NLAPolynomialDegree.readComplex b.memory (upperBase q R initial) (row*initial.indices 0+col)=
    NLAPolynomialDegree.readComplex a.memory (upperBase q R initial) (row*initial.indices 0+col) at he
  simpa only [Nat.mul_comm] using he.trans (by simpa only [Nat.mul_comm] using hV row hr col hc)

end NLARootSeedCoefficientMatrixMachine
end
