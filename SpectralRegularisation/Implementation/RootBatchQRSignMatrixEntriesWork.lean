module

public import SpectralRegularisation.Implementation.RootBatchMeasuredDyadicTargetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed

def signMatrixScale (b : ℕ) (right : Bool) : ℝ:=if right then 1 else groupScale b
def signMatrixDigit (b : ℕ) (right : Bool) (x : ℝ):ℤ:=meshInt (x/signMatrixScale b right) (groupMesh b)
def signMatrixWord (b : ℕ) (right : Bool) (x : ℝ):ℝ:=signMatrixScale b right*groupMesh b*(signMatrixDigit b right x:ℝ)

theorem sign_matrix_scale_pos (b : ℕ) (right : Bool):0<signMatrixScale b right:=by cases right <;> simp [signMatrixScale,groupScale]

theorem sign_matrix_word_error (b : ℕ) (right : Bool) (x : ℝ) :
    |signMatrixWord b right x-x|≤signMatrixScale b right*groupMesh b:=by
  let S:=signMatrixScale b right
  let e:=groupMesh b
  have sp : 0<S:=sign_matrix_scale_pos b right
  have ep : 0<e:=by dsimp [e,groupMesh,groupScale];positivity
  let k:=signMatrixDigit b right x
  have low : (k:ℝ)≤(x/S)/e:=Int.floor_le _
  have high : (x/S)/e<(k:ℝ)+1:=Int.lt_floor_add_one _
  have l:=(le_div_iff₀ ep).mp low
  have h:=(div_lt_iff₀ ep).mp high
  have ll:=(le_div_iff₀ sp).mp l
  have hh:=(div_lt_iff₀ sp).mp h
  change |S*e*(k:ℝ)-x|≤S*e
  rw [abs_le]
  constructor <;> nlinarith only [ll,hh,mul_pos sp ep]

def roundedReferenceW {n : ℕ} (b : Fin n→ℕ) (W : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n):ℂ:=
  ⟨signMatrixWord (b i) false (W i j).re,signMatrixWord (b i) false (W i j).im⟩
def roundedReferenceX {n : ℕ} (b : Fin n→ℕ) (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n):ℂ:=
  ⟨signMatrixWord (b j) true (X i j).re,signMatrixWord (b j) true (X i j).im⟩
end NLARootBatch.Packed
end
