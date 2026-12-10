module

/- Attributed higher-client port of ReferenceCauchyPencilPairFramesWork; original guarded
source SHA256 677c6589b032569539c05b7a0c4dac1e1ab6032301299e38d69d6bf4d10e835d. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilPairDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilPairFrames
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAFFTClientReferenceCauchyPencilPairProgram NLAFFTClientReferenceCauchyPencilPairCalls
open NLAFFTClientReferenceCauchyPencilPairData

structure Frame (lo hi : ℕ) (s t : MachineState) : Prop where
 memory : ∀x,x < lo ∨ hi ≤ x → t.memory x=s.memory x
 indices : ∀i,50300 ≤ i → t.indices i=s.indices i
 reals : ∀i,32 ≤ i → t.registers i=s.registers i

theorem Frame.refl (lo hi : ℕ) (s : MachineState) : Frame lo hi s s :=
 ⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩
theorem Frame.widen {lo hi lo' hi' : ℕ} {s t : MachineState}
    (h : Frame lo hi s t) (hl : lo' ≤ lo) (hh : hi ≤ hi') : Frame lo' hi' s t := by
  refine ⟨?_,h.indices,h.reals⟩
  intro x hx
  apply h.memory
  omega
theorem Frame.trans {lo hi : ℕ} {s t u : MachineState}
    (h : Frame lo hi s t) (g : Frame lo hi t u) : Frame lo hi s u :=
  ⟨fun x hx=>(g.memory x hx).trans (h.memory x hx),
   fun i hi=>(g.indices i hi).trans (h.indices i hi),
   fun i hi=>(g.reals i hi).trans (h.reals i hi)⟩
theorem Frame.join {a b c : ℕ} {s t u : MachineState}
    (h : Frame a b s t) (g : Frame b c t u) (hab : a ≤ b) (hbc : b ≤ c) : Frame a c s u :=
  (h.widen (by omega) hbc).trans (g.widen hab (by omega))
theorem Frame.read_before {lo hi : ℕ} {s t : MachineState} (h : Frame lo hi s t)
    (base count i : ℕ) (hb : base+2*count ≤ lo) (hi : i < count) :
    readComplex t.memory base i=readComplex s.memory base i := by
  apply Complex.ext
  · exact h.memory (base+2*i) (Or.inl (by omega))
  · exact h.memory (base+2*i+1) (Or.inl (by omega))
theorem Frame.read_after {lo hi : ℕ} {s t : MachineState} (h : Frame lo hi s t)
    (base i : ℕ) (hb : hi ≤ base) : readComplex t.memory base i=readComplex s.memory base i := by
  apply Complex.ext
  · exact h.memory (base+2*i) (Or.inr (by omega))
  · exact h.memory (base+2*i+1) (Or.inr (by omega))

theorem prepared_frame (radix b next lo hi : ℕ) (xs : List Assignment) (s : MachineState)
    (hx : xs=setupAssignments ∨ xs=firstAssignments ∨ xs=copyPAssignments ∨
      xs=secondAssignments ∨ xs=copyP1Assignments ∨ xs=differenceAssignments ∨ xs=returnAssignments) :
    Frame lo hi s (prepared radix b next xs s) :=
  ⟨fun x _=>congrFun (prepared_memory radix b next xs s) x,
   fun i hi=>setting_high radix b next xs s hx i hi,
   fun i _=>congrFun (prepared_reals radix b next xs s) i⟩

theorem callResult_frame (radix b next lo hi : ℕ) (s : MachineState) :
    Frame lo hi s (callResult radix b next s) :=
  ⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩

theorem row_index_lt (rows count i j : ℕ) (hi : i < rows) (hj : j < count) : i*count+j < rows*count := by
  have hr:=Nat.mul_le_mul_right count (show i+1 ≤ rows by omega)
  nlinarith only [hr,hj]

theorem Frame.representedMatrix {lo hi : ℕ} {s t : MachineState} (h : Frame lo hi s t)
    (n k lambda K L R : ℕ) (hlambda : lambda+2*n ≤ lo) (hK : K+2*k*k ≤ lo)
    (hL : L+2*k*n ≤ lo) (hR : R+2*n*k ≤ lo) :
    NLAFFTClientReferenceCauchyPencilCharpolyValues.representedMatrix n k lambda K L R t.memory=
      NLAFFTClientReferenceCauchyPencilCharpolyValues.representedMatrix n k lambda K L R s.memory := by
  have hLambda : NLAFFTClientReferenceCauchyPencilCharpolyValues.lambdaVector n lambda t.memory=
      NLAFFTClientReferenceCauchyPencilCharpolyValues.lambdaVector n lambda s.memory := by
    funext i
    exact h.read_before lambda n i.val hlambda i.isLt
  have hSmall : NLAFFTClientReferenceCauchyPencilCharpolyValues.smallMatrix k K t.memory=
      NLAFFTClientReferenceCauchyPencilCharpolyValues.smallMatrix k K s.memory := by
    funext i j
    exact h.read_before K (k*k) (i.val*k+j.val) (by nlinarith only [hK])
      (row_index_lt k k i.val j.val i.isLt j.isLt)
  have hLeft : NLAFFTClientReferenceCauchyPencilCharpolyValues.leftMatrix n k L t.memory=
      NLAFFTClientReferenceCauchyPencilCharpolyValues.leftMatrix n k L s.memory := by
    funext i j
    exact h.read_before L (k*n) (i.val*n+j.val) (by nlinarith only [hL])
      (row_index_lt k n i.val j.val i.isLt j.isLt)
  have hRight : NLAFFTClientReferenceCauchyPencilCharpolyValues.rightMatrix n k R t.memory=
      NLAFFTClientReferenceCauchyPencilCharpolyValues.rightMatrix n k R s.memory := by
    funext i j
    exact h.read_before R (n*k) (i.val*k+j.val) (by nlinarith only [hR])
      (row_index_lt n k i.val j.val i.isLt j.isLt)
  simp only [NLAFFTClientReferenceCauchyPencilCharpolyValues.representedMatrix,hLambda,hSmall,hLeft,hRight]

end NLAFFTClientReferenceCauchyPencilPairFrames
