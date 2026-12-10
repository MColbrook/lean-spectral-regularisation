module

public import SpectralRegularisation.Implementation.RootSeedCoefficientUpperSemanticWork

@[expose] public section

/-! The executed upper table is a unit whenever its original top word is one.
This uses the actual monic word, without requiring an inverse witness. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientMatrixMachine
open DeterministicSpectralRegularisation

theorem computed_upper_isUnit (n : ℕ) (initial f : MachineState)
    (hN : initial.indices 0=n)
    (hData : NLARootSeedCoefficientUpperMachine.Data initial f)
    (hTop : NLAPolynomialDegree.readComplex initial.memory (initial.indices 15) n=1) :
    IsUnit (NLARootSeedKrylovWordBridge.matrixWords n (initial.indices 17) f.memory) := by
  let T := NLARootSeedKrylovWordBridge.matrixWords n (initial.indices 17) f.memory
  have hUpper : T.IsUpperTriangular := by
    intro row col hij
    have hr : row.val < initial.indices 0 := by rw [hN]; exact row.isLt
    have hc : col.val < initial.indices 0 := by rw [hN]; exact col.isLt
    have hv := hData.upper_values row.val hr col.val hc
    have hnot : ¬ row.val ≤ col.val := not_le_of_gt hij
    change NLAPolynomialDegree.readComplex f.memory (initial.indices 17) (row.val*n+col.val)=0
    simpa only [hN,Nat.mul_comm,if_neg hnot] using hv
  have hDiagonal (i : Fin n) : T i i=1 := by
    have hi : i.val < initial.indices 0 := by rw [hN]; exact i.isLt
    have hv := hData.upper_values i.val hi i.val hi
    have hread : T i i=NLAPolynomialDegree.readComplex initial.memory (initial.indices 15) n := by
      change NLAPolynomialDegree.readComplex f.memory (initial.indices 17) (i.val*n+i.val)=_
      simpa only [hN,Nat.mul_comm,if_pos le_rfl,Nat.add_sub_cancel_right] using hv
    exact hread.trans hTop
  have hdet : T.det=1 := by
    rw [Matrix.det_of_isUpperTriangular hUpper]
    simp only [hDiagonal,Finset.prod_const_one]
  apply (Matrix.isUnit_iff_isUnit_det T).mpr
  rw [hdet]
  exact isUnit_one

end NLARootSeedCoefficientMatrixMachine
end
