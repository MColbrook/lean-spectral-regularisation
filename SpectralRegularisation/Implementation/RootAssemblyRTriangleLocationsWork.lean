module

public import SpectralRegularisation.Implementation.RootAssemblyRPlaneLocationsWork
public import SpectralRegularisation.Implementation.RootBatchPrepareTrianglePlanesWork
public import SpectralRegularisation.Implementation.RootBatchExtractTriangleColumnsWork
public import SpectralRegularisation.Implementation.RootBatchScaleTriangleForPackingWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARealRegisterFrames


theorem prepare_triangle_plane_locations (a : MachineState) (pc : a.pc=0) (n d m start base b : ℕ)
    (N : a.indices 133020=n) (D : a.indices 133021=d) (M : a.indices 133022=m)
    (S : a.indices 133024=start) (A : a.indices 133023=base) (rows : d≤n) (width : start+m≤n)
    (live : base+2*(n*n)≤a.indices 31) (n1 : 1≤n) (budget : (2*n)^4≤2^b)
    (bits : a.indices 132702=26*b) (mesh : a.registers 132730=groupMesh b)
    (shift : a.registers 132731=(groupMantissa b:ℝ)) (radix : a.registers 132732=((2^(26*b):ℕ):ℝ))
    (R : ℕ→ℕ→ℂ) (input : ∀ i<d,∀ j<m,NLAPolynomialDegree.readComplex a.memory base (i*n+start+j)=R i (start+j))
    (bound : ∀ i<d,∀ j<m,‖R i (start+j)‖≤4) :
    ∃ t f,execute prepareTrianglePlanes t a=some f ∧ Halted prepareTrianglePlanes f ∧
      t≤d*(12*m+16)+18*(d*m)+2*(d*m*(7*(26*b)+26)+4*d+m*(15*d+12)+34)+60 ∧
      (∀ p,Resident (26*b) d m (groupMantissa b:ℤ)
        (fun i j=>meshInt (complexPlane p (R i (start+j)/4)) (groupMesh b))
        (f.indices (planeColumn p)) (f.indices (planeBias p)) f.memory) ∧
      (∀ p,f.indices (planeColumn p)+m≤f.indices 31 ∧ f.indices (planeBias p)+d≤f.indices 31) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      PlaneLocations (a.indices 31+2*start+2*(d*m)) d m planeColumn planeBias f :=by
  obtain ⟨s,g,copy,hg,time,pos,size,data,old,_⟩:=extract_triangle_columns a pc n d m start base N D M S A rows width live
  let c:={g with pc:=0}
  have gd : c.indices 133021=d:=(execute_keeps_index _ _ _ _ _ (by unfold programKeepsIndex;decide +kernel) copy).trans D
  have gm : c.indices 133022=m:=(execute_keeps_index _ _ _ _ _ (by unfold programKeepsIndex;decide +kernel) copy).trans M
  obtain ⟨h,scale,hh,ptr,ht,wt,front,scaled,keep⟩:=scale_triangle_for_packing c rfl
  let e:={h with pc:=0}
  have hb : e.indices 132702=26*b:=(execute_keeps_index _ _ _ _ _ (by unfold programKeepsIndex;decide +kernel) scale).trans
    ((execute_keeps_index _ _ _ _ _ (by unfold programKeepsIndex;decide +kernel) copy).trans bits)
  have sr : ∀ k,132730≤k → h.registers k=c.registers k:=by
    apply execute_keeps_large_reals _ _ _ _ _ _ scale;unfold programRealWritesBelow;decide +kernel
  have cr : ∀ k,132730≤k → g.registers k=a.registers k:=by
    apply execute_keeps_large_reals _ _ _ _ _ _ copy;unfold programRealWritesBelow;decide +kernel
  have regs (k : ℕ) (hk : 132730≤k) : e.registers k=a.registers k:=(sr k hk).trans (cr k hk)
  change h.indices 31=g.indices 133025+2*g.indices 133026 at front
  have widthOK (i : ℕ) (hi : i<d) (j : ℕ) (hj : j<m) : i*m+j<d*m:=by
    have up:=Nat.mul_le_mul_right m hi
    rw [Nat.succ_mul] at up;omega
  obtain ⟨u,f,pack,hf,delay,_,planes,ranges,untouched,locations⟩:=pack_complex_matrix_locations e rfl n b d m (fun i j=>R i (start+j)/4)
    (ht.trans gd) (wt.trans gm) n1 budget hb ((regs _ (by decide)).trans mesh) ((regs _ (by decide)).trans shift)
    ((regs _ (by decide)).trans radix)
    (by change h.indices 132854+2*(d*m)≤h.indices 31;rw [front,ptr];change g.indices 133025+2*(d*m)≤_;rw [size])
    (by intro i hi j hj;exact (scaled _ (size ▸ widthOK i hi j hj)).trans (congrArg (fun z : ℂ=>z/4) ((data i hi j hj).trans (input i hi j hj))))
    (by intro i hi j hj;rw [norm_div];norm_num;linarith [bound i hi j hj])
  have mid:=execute_sequence _ _ _ _ _ _ _ scale hh pack
  have exactTop : e.indices 31 = a.indices 31+2*start+2*(d*m) := by
    change h.indices 31 = _
    rw [front,pos,size]
  rw [exactTop] at locations
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ copy hg mid,halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,planes,ranges,?_,⟨locations.realBias,locations.realColumn,locations.imagBias,locations.imagColumn,locations.frontier⟩⟩
  · change s+1+(18*g.indices 133026+20+1+u)≤_;rw [size];omega
  · intro x hx
    have small : x<g.indices 133025:=by rw [pos];omega
    exact (untouched x (by change x<h.indices 31;rw [front];omega)).trans ((keep x (Or.inl small)).trans (old x hx))
end NLARootBatch.Packed
end
