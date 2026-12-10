module

public import SpectralRegularisation.Implementation.RootBatchComplexMatrixTablesWork
public import SpectralRegularisation.Implementation.RootBatchQRSignMatrixEntriesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def signScaledMatrix (b : ℕ) (side : Bool) (z : ℂ):ℂ:=z/(signMatrixScale b side:ℂ)

theorem sign_plane_scaled (b : ℕ) (side part : Bool) (z : ℂ):
    complexPlane part (signScaledMatrix b side z)=complexPlane part z/signMatrixScale b side:=by
  cases part <;> simp [complexPlane,signScaledMatrix,Complex.div_ofReal_re,Complex.div_ofReal_im]

theorem pack_sign_coordinates (a : MachineState) (pc : a.pc=0) (n m b : ℕ) (side : Bool) (z : ℕ→ℕ→ℂ)
    (n1 : 1≤n) (budget : (2*n)^4≤2^b)
    (ht : a.indices 132852=m) (wd : a.indices 132853=n) (kb : a.indices 132702=26*b)
    (sh : a.registers 132731=(groupMantissa b:ℝ)) (rd : a.registers 132732=((2^(26*b):ℕ):ℝ)) (mesh : a.registers 132730=groupMesh b)
    (span : a.indices 132854+2*(m*n)≤a.indices 31)
    (input : ∀ i<m,∀ j<n,NLAPolynomialDegree.readComplex a.memory (a.indices 132854) (i*n+j)=signScaledMatrix b side (z i j))
    (size : ∀ i<m,∀ j<n,‖z i j‖≤signMatrixScale b side) :
    ∃ t f,execute buildBothPlanes t a=some f ∧ Halted buildBothPlanes f ∧
      t≤2*(m*n*(7*(26*b)+26)+4*m+n*(15*m+12)+34)+1 ∧ f.indices 31=a.indices 31+2*(m*n+m+n) ∧
      (∀ p,Resident (26*b) m n (groupMantissa b:ℤ) (fun i j=>signMatrixDigit b side (complexPlane p (z i j)))
        (f.indices (planeColumn p)) (f.indices (planeBias p)) f.memory) ∧
      (∀ p,f.indices (planeColumn p)+n≤f.indices 31 ∧ f.indices (planeBias p)+m≤f.indices 31) ∧
      ∀ x,x<a.indices 31 → f.memory x=a.memory x:=by
  have bound (i : ℕ) (hi : i<m) (j : ℕ) (hj : j<n) : ‖signScaledMatrix b side (z i j)‖≤1:=by
    have S:=sign_matrix_scale_pos b side
    rw [signScaledMatrix,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos S,div_le_one S];exact size i hi j hj
  obtain ⟨t,f,ex,hh,ct,front,tab,live,fr⟩:=pack_complex_matrix a pc n b m n (fun i j=>signScaledMatrix b side (z i j))
    ht wd n1 budget kb mesh sh rd span input bound
  refine ⟨t,f,ex,hh,ct,front,?_,live,fr⟩
  intro p;simpa only [sign_plane_scaled,signMatrixDigit] using tab p
end NLARootBatch.Packed
end
