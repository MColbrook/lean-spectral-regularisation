module

public import SpectralRegularisation.Implementation.BrentKungRawPowerProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawPowerGeometry
open Polynomial

def normalizedModulus (W : Polynomial ℂ) : Polynomial ℂ :=
 NLAComplexPolynomialScale.scaledPolynomial W W.leadingCoeff
def residueBase (NW B : ℕ) : ℕ := B+2*NW
def nodeArena (NW e B : ℕ) : ℕ := residueBase NW B+2*e
def powerArena (radix NW NV e B : ℕ) : ℕ :=
 nodeArena NW e B+(134*radix+24)*(NW+NV+1)
def workspaceEnd (radix NW NV e B : ℕ) : ℕ :=
 powerArena radix NW NV e B+(335*radix+58)*e

theorem normalizedModulus_monic (W : Polynomial ℂ) (hW : W≠0) : (normalizedModulus W).Monic :=
 NLAComplexPolynomialScale.scaledPolynomial_monic W hW

theorem normalizedModulus_natDegree (W : Polynomial ℂ) (hW : W≠0) :
 (normalizedModulus W).natDegree=W.natDegree := by
 have hPoly : normalizedModulus W=C (W.leadingCoeff⁻¹)*W := by
   apply Polynomial.ext
   intro i
   simp only [normalizedModulus,NLAComplexPolynomialScale.scaledPolynomial_coeff,coeff_C_mul,div_eq_mul_inv]
   ring
 rw [hPoly,natDegree_mul (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hW))) hW,
   natDegree_C,zero_add]

theorem normalizedModulus_one (W : Polynomial ℂ) (hW : W≠0) (hDegree : W.natDegree=0) :
 normalizedModulus W=1 := by
 have hM := normalizedModulus_monic W hW
 have hD : (normalizedModulus W).natDegree=0 := (normalizedModulus_natDegree W hW).trans hDegree
 have hLeading : (normalizedModulus W).leadingCoeff=1 := hM
 have hZero : (normalizedModulus W).coeff 0=1 := by
   simpa only [hD,hLeading] using (coeff_natDegree (p:=normalizedModulus W))
 apply Polynomial.ext
 intro i
 by_cases hI : i=0
 · subst i
   simpa using hZero
 · rw [coeff_eq_zero_of_natDegree_lt (by omega : (normalizedModulus W).natDegree < i)]
   simp [Polynomial.coeff_one,hI]

theorem constant_residue (W v : Polynomial ℂ) (hW : W≠0) (hDegree : W.natDegree=0) :
 v^(W.natDegree+1)%normalizedModulus W=0 := by
 rw [normalizedModulus_one W hW hDegree]
 simp

theorem node_end_le_power_arena (radix NW NV e B : ℕ) (hCount : e+1≤NW) :
 NLAPolynomialRemainderNodeCalls.workspaceEnd radix NV (nodeArena NW e B) e≤powerArena radix NW NV e B := by
 exact NLAPolynomialRemainderNodeBounds.workspaceEnd_le radix NV (nodeArena NW e B) e (e+1) (NW+NV+1)
   (by omega) (by omega) le_rfl

theorem power_end_eq (radix NW NV e B : ℕ) :
 NLABrentKungModularPowerData.workspaceEnd radix e (powerArena radix NW NV e B)=workspaceEnd radix NW NV e B := by
 dsimp [workspaceEnd,NLABrentKungModularPowerData.workspaceEnd,NLABrentKungModularPowerData.workBase,
   NLABrentKungModularProductProgram.workspaceEnd]
 ring

theorem ordered_buffers (radix NW NV e B : ℕ) (hCount : e+1≤NW) :
 B+2*(e+1)≤residueBase NW B ∧
 residueBase NW B+2*e=nodeArena NW e B ∧
 nodeArena NW e B≤powerArena radix NW NV e B ∧
 powerArena radix NW NV e B≤workspaceEnd radix NW NV e B := by
 have hMul := Nat.mul_le_mul_left 2 hCount
 dsimp [residueBase,nodeArena,powerArena,workspaceEnd]
 omega

end NLABrentKungRawPowerGeometry
