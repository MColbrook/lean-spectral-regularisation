module

public import SpectralRegularisation.Implementation.RootBatchMeasuredTargetProductWork
public import SpectralRegularisation.Implementation.RootBatchMixedTargetRadixWork
public import SpectralRegularisation.Implementation.RootBatchMixedTargetOffPoleWork

@[expose] public section

/-! A selected target's actual matrix-vector read at an explicit dyadic
precision. Both input arrays are signed. The output error applies to
the stored real word at the target, prior to complex division. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

def groupScale (b : ℕ) : ℝ := ((2^b:ℕ):ℝ)
def groupMesh (b : ℕ) : ℝ := (groupScale b)⁻¹^8
def groupMantissa (b : ℕ) : ℕ := 2^(12*b)

theorem measured_dyadic (a : MachineState) (pc : a.pc=0) (N b rows w : ℕ) (n1 : 1≤N) (small : w≤N)
    (budget : (2*N)^4≤2^b) (mat : ℕ→ℕ→ℝ)
    (entries : ∀ i<rows,∀ j<w,|mat i j|≤1)
    (observed : ∀ j<w,|QuantArray.atWord a j|≤16*(N:ℝ)*groupScale b)
    (first : a.indices 131074=0) (kb : a.indices 131012=(26*b)) (mesh : a.registers 131027=(groupMesh b)) (shift : a.registers 131028=((groupMantissa b):ℝ))
    (rd : a.registers 131029=(2:ℝ)^(26*b)) (count : a.indices 131070=w)
    (apart : ∀ j<w,a.indices 131071+j*a.indices 131072<a.indices 131073)
    (colBefore : a.indices 131001+w≤a.indices 131073) (biasBefore : a.indices 131013+rows≤a.indices 131073)
    (inputs : a.indices 131002=a.indices 131073) (unit : a.registers 131009=1)
    (dim : a.indices 131000=w) (bound : a.registers 131010=((groupMantissa b):ℝ)) (height : a.indices 131011=rows)
    (zero : a.indices 131022=0) (radix : a.registers 131015=((2^(26*b):ℕ):ℝ))
    (width : a.registers 131016=((2^(26*b):ℕ):ℝ)^rows) (scale : a.registers 131017=(groupMesh b)*(groupMesh b))
    (out : a.indices 131073+w≤a.indices 131014)
    (resident : Resident (26*b) rows w ((groupMantissa b):ℤ) (fun i j=>meshInt (mat i j) (groupMesh b)) (a.indices 131001) (a.indices 131013) a.memory) :
    ∃ (t : ℕ) (f : MachineState),execute measuredProduct t a=some f ∧ Halted measuredProduct f ∧
      t≤w*(7*(26*b)+37)+rows*(7*(26*b)+27)+9 ∧
      (∀ i<rows,|(∑ j∈Finset.range w,mat i j*QuantArray.atWord a j)-f.memory (a.indices 131014+i)|≤(N:ℝ)*((groupMesh b)*(16*(N:ℝ)*groupScale b)+2*(groupMesh b))) ∧
      (∀ x,x<a.indices 131073 → f.memory x=a.memory x) := by
  obtain ⟨one,db,rsize,vecCap,matCap⟩:=dyadic_target_choices N b n1 budget
  have sp : 0<groupScale b:=by unfold groupScale;positivity
  have so : 1≤groupScale b:=by unfold groupScale;exact_mod_cast Nat.one_le_pow _ _ (by decide : 0<2)
  have ep : 0<groupMesh b:=by unfold groupMesh;positivity
  have e1 : groupMesh b≤1:=by unfold groupMesh;exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ so)
  change 16*(N:ℝ)*groupScale b≤(groupMantissa b:ℝ)*groupMesh b at vecCap
  change 1≤(groupMantissa b:ℝ)*groupMesh b at matCap
  have rx : (4*w:ℤ)*((groupMantissa b:ℕ):ℤ)^2<(2^(26*b):ℕ):=by
    apply lt_of_le_of_lt _ rsize
    unfold groupMantissa
    gcongr
  have mb (i : ℕ) (hi : i<rows) (j : ℕ) (hj : j<w):=component_mesh_bounds (mat i j) (groupMesh b) (groupMantissa b) ep
    (by have q:=abs_le.mp ((entries i hi j hj).trans matCap);simpa only [neg_mul] using q)
  have am (i : ℕ) (hi : i<rows) (j : ℕ) (hj : j<w) : |mat i j-groupMesh b*(meshInt (mat i j) (groupMesh b):ℝ)|≤groupMesh b:=by
    simpa only [mul_comm (groupMesh b)] using (mb i hi j hj).2.2
  have mu (i : ℕ) (hi : i<rows) (j : ℕ) (hj : j<w) : |groupMesh b*(meshInt (mat i j) (groupMesh b):ℝ)|≤2:=by
    have eA:=abs_le.mp (am i hi j hj)
    have mA:=abs_le.mp (entries i hi j hj)
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨t,f,run,halt,clock,vals,keep⟩:=measured_product a pc (26*b) (groupMantissa b) rows w (groupMesh b) (groupMesh b) ep ep mat
    (fun i j=>meshInt (mat i j) (groupMesh b)) 2 (16*(N:ℝ)*groupScale b) one db rx
    (fun i hi j hj=>⟨(mb i hi j hj).1,(mb i hi j hj).2.1⟩) am mu
    (fun j hj=>by have q:=abs_le.mp ((observed j hj).trans vecCap);simpa only [neg_mul] using q) observed
    first kb mesh shift rd count apart colBefore biasBefore inputs unit dim bound height zero radix width scale out resident
  refine ⟨t,f,run,halt,clock,?_,keep⟩
  intro i hi
  apply (vals i hi).trans
  gcongr
end NLARootBatch.Packed
end
