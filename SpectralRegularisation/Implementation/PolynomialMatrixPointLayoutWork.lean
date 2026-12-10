module

public import SpectralRegularisation.Implementation.PolynomialMatrixPointProgramWork

@[expose] public section

/-! Closed descriptions of addresses actually computed by setupAssignments.
The extra2m gap pays for the checked strided gather's conservative span. -/
noncomputable section
namespace NLAPolynomialMatrixPointLayout
open Matrix DeterministicSpectralRegularisation

def valuesEnd (base k m : ℕ) : ℕ := base+2*(k*k)*m
def pointBase (output k t : ℕ) : ℕ := output+2*(k*k)*t
def temporaryA (output k m : ℕ) : ℕ := valuesEnd output k m+2*m
def temporaryB (output k m : ℕ) : ℕ := temporaryA output k m+2*(k*k)
def arena (output k m : ℕ) : ℕ := temporaryB output k m+2*k*k
def endAddress (q R output k m : ℕ) : ℕ :=
  arena output k m+3*(R*q*q)+16*(q^(Nat.clog q k))*(q^(Nat.clog q k))+3*Nat.clog q k

def pointMatrix (memory : ℕ → ℝ) (base k m t : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => NLAToomStridedGather.complexWord memory base ((i.val*k+j.val)*m+t)

theorem point_output_before_temporary (output k m t : ℕ) (ht : t<m) :
    pointBase output k t+2*k*k ≤ temporaryA output k m := by
  have h := Nat.mul_le_mul_left (2*(k*k)) (show t+1 ≤ m by omega)
  dsimp only [pointBase,temporaryA,valuesEnd]
  nlinarith

theorem gather_before_temporaryA (base output k m t : ℕ)
    (hBefore : valuesEnd base k m ≤ output) (ht : t<m) :
    base+2*t+2*m*(k*k) ≤ temporaryA output k m := by
  dsimp only [valuesEnd] at hBefore
  dsimp only [temporaryA,valuesEnd]
  nlinarith

theorem gather_before_temporaryB (base output k m t : ℕ)
    (hBefore : valuesEnd base k m ≤ output) (ht : t<m) :
    base+2*t+2*m*(k*k) ≤ temporaryB output k m := by
  have h := gather_before_temporaryA base output k m t hBefore ht
  dsimp only [temporaryB]
  omega

theorem squares_separate (output k m : ℕ) :
    temporaryA output k m+2*(k*k) ≤ temporaryB output k m := by rfl

theorem rawEnd_eq_arena (output k m t : ℕ) (ht : t<m) :
    NLAMatrixRootSetup.rawEnd k (temporaryA output k m) (temporaryB output k m)
      (pointBase output k t)=arena output k m := by
  have hA : temporaryA output k m+2*k*k ≤ temporaryB output k m+2*k*k := by
    dsimp only [temporaryB]
    omega
  have hOutput := point_output_before_temporary output k m t ht
  have hB : pointBase output k t+2*k*k ≤ temporaryB output k m+2*k*k := by
    dsimp only [temporaryB]
    omega
  simp only [NLAMatrixRootSetup.rawEnd,max_eq_right hA,max_eq_left hB,arena]

theorem workspaceEnd_eq_endAddress (q R output k m t : ℕ) (ht : t<m) :
    NLAUniformMatrixRoot.workspaceEnd q R k (temporaryA output k m) (temporaryB output k m)
      (pointBase output k t)=endAddress q R output k m := by
  simp only [NLAUniformMatrixRoot.workspaceEnd,rawEnd_eq_arena output k m t ht,endAddress]

theorem point_input_word (memory : ℕ → ℝ) (base m t entry : ℕ) :
    NLAToomStridedGather.complexWord memory (base+2*t) (m*entry)=
      NLAToomStridedGather.complexWord memory base (entry*m+t) := by
  have h : base+2*t+2*(m*entry)=base+2*(entry*m+t) := by ring
  simp only [NLAToomStridedGather.complexWord,h]

theorem gathered_matrix (source target : ℕ → ℝ) (base destination k m t : ℕ)
    (hGather : ∀ entry < k*k,
      NLAToomStridedGather.complexWord target destination entry=
        NLAToomStridedGather.complexWord source (base+2*t) (m*entry)) :
    NLAMatrixMemoryRefinement.readMatrix target destination k=pointMatrix source base k m t := by
  ext i j
  have hIndex : k*i.val+j.val<k*k := by
    have hi := i.isLt
    have hj := j.isLt
    nlinarith
  have h := hGather (k*i.val+j.val) hIndex
  rw [point_input_word] at h
  simpa only [NLAMatrixMemoryRefinement.readMatrix,NLAMatrixBlockGather.complexWord,
    NLAToomStridedGather.complexWord,pointMatrix,Nat.mul_comm k i.val] using h

end NLAPolynomialMatrixPointLayout
