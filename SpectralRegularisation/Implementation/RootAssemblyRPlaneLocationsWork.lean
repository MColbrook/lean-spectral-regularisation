module

public import SpectralRegularisation.Implementation.RootBatchComplexMatrixTablesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARealRegisterFrames

/-- Actual addresses of the bias vector and the column vector for each plane. -/
structure PlaneLocations (top d m : ℕ) (column bias : Bool → ℕ) (s : MachineState) : Prop where
  realBias : s.indices (bias false)=top+d*m
  realColumn : s.indices (column false)=top+d*m+d
  imagBias : s.indices (bias true)=top+2*(d*m)+d+m
  imagColumn : s.indices (column true)=top+2*(d*m)+2*d+m
  frontier : s.indices 31=top+2*(d*m+d+m)

theorem pack_complex_matrix_locations (a : MachineState) (pc : a.pc=0) (N b rows w : ℕ) (matrix : ℕ→ℕ→ℂ)
    (height : a.indices 132852=rows) (width : a.indices 132853=w) (n1 : 1≤N) (budget : (2*N)^4≤2^b)
    (bits : a.indices 132702=26*b) (mesh : a.registers 132730=groupMesh b)
    (shift : a.registers 132731=(groupMantissa b:ℝ)) (radix : a.registers 132732=((2^(26*b):ℕ):ℝ))
    (span : a.indices 132854+2*(rows*w)≤a.indices 31)
    (input : ∀ i<rows,∀ j<w,NLAPolynomialDegree.readComplex a.memory (a.indices 132854) (i*w+j)=matrix i j)
    (bound : ∀ i<rows,∀ j<w,‖matrix i j‖≤1) :
    ∃ t f,execute buildBothPlanes t a=some f ∧ Halted buildBothPlanes f ∧
      t≤2*(rows*w*(7*(26*b)+26)+4*rows+w*(15*rows+12)+34)+1 ∧
      f.indices 31=a.indices 31+2*(rows*w+rows+w) ∧
      (∀ p,Resident (26*b) rows w (groupMantissa b:ℤ) (fun i j=>meshInt (complexPlane p (matrix i j)) (groupMesh b))
        (f.indices (planeColumn p)) (f.indices (planeBias p)) f.memory) ∧
      (∀ p,f.indices (planeColumn p)+w≤f.indices 31 ∧ f.indices (planeBias p)+rows≤f.indices 31) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧ PlaneLocations (a.indices 31) rows w planeColumn planeBias f := by
  obtain ⟨t,f,go,hh,spent,fb,fc,ft,realData,old⟩:=pack_matrix_plane a pc false N b rows w
    (fun i j=>complexPlane false (matrix i j)) height width n1 budget bits mesh shift radix span
    (fun i hi j hj=>congrArg (complexPlane false) (input i hi j hj)) (fun i hi j hj=>bounded_plane false _ (bound i hi j hj))
  obtain ⟨hgt,wd,src,hb,_,_,reg⟩:=matrix_plane_frame false go
  let c:={f with pc:=0}
  have orig (i : ℕ) (hi : i<rows) (j : ℕ) (hj : j<w) :
      complexPlane true (NLAPolynomialDegree.readComplex c.memory (c.indices 132854) (i*w+j))=complexPlane true (matrix i j):=by
    have up : i*w+w≤rows*w:=by rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ hi
    apply congrArg (complexPlane true)
    change NLAPolynomialDegree.readComplex f.memory (f.indices 132854) _=_
    rw [src,NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ old (by omega),input i hi j hj]
  obtain ⟨u,g,run,hg,delay,gb,gc,gt,imagData,keep⟩:=pack_matrix_plane c rfl true N b rows w
    (fun i j=>complexPlane true (matrix i j)) (hgt.trans height) (wd.trans width) n1 budget (hb.trans bits)
    ((reg _ (by decide)).trans mesh) ((reg _ (by decide)).trans shift) ((reg _ (by decide)).trans radix)
    (by change f.indices 132854+2*(rows*w)≤f.indices 31;omega) orig (fun i hi j hj=>bounded_plane true _ (bound i hi j hj))
  obtain ⟨_,_,_,_,presC,presB,_⟩:=matrix_plane_frame true run
  change g.indices (planeColumn false)=f.indices (planeColumn false) at presC
  change g.indices (planeBias false)=f.indices (planeBias false) at presB
  change g.indices 31=f.indices 31+rows*w+rows+w at gt
  change g.indices (planeBias true)=f.indices 31+rows*w at gb
  change g.indices (planeColumn true)=f.indices 31+rows*w+rows at gc
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hh run,halted_sequence _ _ _ hg,by omega,?_,?_,?_,?_,?_⟩
  · change g.indices 31=_;omega
  · intro p;cases p
    · change Resident _ _ _ _ _ (g.indices (planeColumn false)) (g.indices (planeBias false)) g.memory
      rw [presC,presB];exact realData.transport (f.indices 31) (by omega) (by omega) keep
    · exact imagData
  · intro p;change g.indices (planeColumn p)+w≤g.indices 31 ∧ g.indices (planeBias p)+rows≤g.indices 31
    cases p <;> constructor <;> omega
  · intro x hx;exact (keep x (by change x<f.indices 31;omega)).trans (old x hx)
  · refine ⟨?_,?_,?_,?_,?_⟩
    · exact presB.trans fb
    · exact presC.trans fc
    · change g.indices (planeBias true)=_
      omega
    · change g.indices (planeColumn true)=_
      omega
    · change g.indices 31=_
      omega
end NLARootBatch.Packed
end
