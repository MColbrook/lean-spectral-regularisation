module

public import SpectralRegularisation.Implementation.RootBatchMatrixPlaneSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

/-- From an ordinary, possibly interleaved complex matrix, one fixed call builds
the scaled signed integer table used by a real packed multiply. Both the
integer digit rectangle and its packed column and bias arrays are costed. -/
theorem pack_matrix_plane (a : MachineState) (pc : a.pc=0) (p : Bool) (N b rows w : ℕ)
    (mat : ℕ→ℕ→ℝ) (height : a.indices 132852=rows) (width : a.indices 132853=w)
    (n1 : 1≤N) (budget : (2*N)^4≤2^b) (bits : a.indices 132702=26*b)
    (mesh : a.registers 132730=groupMesh b) (shift : a.registers 132731=(groupMantissa b:ℝ))
    (radix : a.registers 132732=((2^(26*b):ℕ):ℝ))
    (span : a.indices 132854+2*(rows*w)≤a.indices 31)
    (input : ∀ i<rows,∀ j<w,complexPlane p (NLAPolynomialDegree.readComplex a.memory (a.indices 132854) (i*w+j))=mat i j)
    (bound : ∀ i<rows,∀ j<w,|mat i j|≤1) :
    ∃ t f,execute (buildPlane p) t a=some f ∧ Halted (buildPlane p) f ∧
      t≤rows*w*(7*(26*b)+26)+4*rows+w*(15*rows+12)+34 ∧
      f.indices (planeBias p)=a.indices 31+rows*w ∧ f.indices (planeColumn p)=a.indices 31+rows*w+rows ∧
      f.indices 31=a.indices 31+rows*w+rows+w ∧
      Resident (26*b) rows w (groupMantissa b:ℤ) (fun i j=>meshInt (mat i j) (groupMesh b))
        (f.indices (planeColumn p)) (f.indices (planeBias p)) f.memory ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) := by
  obtain ⟨header,hh⟩:=plane_header a p pc
  let c:={planeReady a p with pc:=0}
  have d : PlaneShape a c p:={plane_shape a p with}
  obtain ⟨_,db,_,_,cap⟩:=dyadic_target_choices N b n1 budget
  change 1≤(groupMantissa b:ℝ)*groupMesh b at cap
  have count : c.indices 131070=rows*w:=by rw [d.count,height,width]
  have atv (i : ℕ) (hi : i<rows) (j : ℕ) (hj : j<w) : QuantArray.atWord c (i*w+j)=mat i j:=
    (plane_read d _).trans (input i hi j hj)
  have room (k : ℕ) (hk : k<rows*w) : c.indices 131071+k*c.indices 131072<c.indices 131073:=by
    rw [d.raw,d.stride,d.fresh];cases p <;> simp <;> omega
  have small (k : ℕ) (hk : k<rows*w) :
      -(groupMantissa b:ℝ)*groupMesh b≤QuantArray.atWord c k ∧ QuantArray.atWord c k≤(groupMantissa b:ℝ)*groupMesh b:=by
    have wp : 0<w:=Nat.pos_of_ne_zero (fun hw=>by simp [hw] at hk)
    have ihi : k/w<rows:=by apply (Nat.div_lt_iff_lt_mul wp).2;simpa [Nat.mul_comm] using hk
    have jhi:=Nat.mod_lt k wp
    have eq : k/w*w+k%w=k:=by rw [Nat.mul_comm];exact Nat.div_add_mod k w
    have val:=atv _ ihi _ jhi;rw [eq] at val
    have both:=abs_le.mp ((bound _ ihi _ jhi).trans cap);rw [val];simpa only [neg_mul] using both
  have radix' : c.registers 131029=(2:ℝ)^(26*b):=by rw [d.radix,radix];norm_cast
  have dest : c.indices 131043=c.indices 131073+rows*w:=by rw [d.bias,height,width]
  have cols : c.indices 131044=c.indices 131043+rows:=by rw [d.cols,height]
  obtain ⟨t,f,ex,done,cost,res,old⟩:=quantize_and_pack c rfl (26*b) (groupMantissa b) rows w (groupMesh b) mat d.zero
    (d.bits.trans bits) (d.mesh.trans mesh) (d.shift.trans shift) radix' (by unfold groupMesh groupScale;positivity) db count room small atv
    d.first (d.rows.trans height) (d.width.trans width) d.source (d.digit.trans shift) (d.power.trans radix) dest cols
  obtain ⟨ft,ix⟩:=table_index_frames ex
  have cb : f.indices (planeBias p)=c.indices 131043:=(ix _ (by cases p <;> decide)).trans d.pubBias
  have cc : f.indices (planeColumn p)=c.indices 131044:=(ix _ (by cases p <;> decide)).trans d.pubCol
  have final : f.indices 31=c.indices 131044+w:=by rw [ft,d.frontier,width]
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ header hh ex,halted_sequence _ _ _ done,by omega,?_,?_,?_,?_,?_⟩
  · change f.indices (planeBias p)=_;rw [cb,dest,d.fresh]
  · change f.indices (planeColumn p)=_;rw [cc,cols,dest,d.fresh]
  · change f.indices 31=_;rw [final,cols,dest,d.fresh]
  · change Resident _ _ _ _ _ (f.indices (planeColumn p)) (f.indices (planeBias p)) f.memory;rw [cc,cb];exact res
  · intro x hx;exact (old x (d.fresh ▸ hx)).trans (congrFun d.mem x)
end NLARootBatch.Packed
end
