module

public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseCostSizeWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialParametersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open NLARootLocalStagePotential NLARootFirstIndividualPhase

theorem round_transform_length (p : Parameters) {Ab u : ℕ}
    (amplitude : (Ab:ℝ)≤2+128*(p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ)))
    (h : u≤commonSize (p.n+Ab)) :
    (u:ℝ)≤(2:ℝ)^24*((p.n:ℝ)+1)^((3:ℝ)/2)*((p.L:ℝ)+1) := by
  let N : ℝ:=(p.n:ℝ)+1
  let H : ℝ:=(p.L:ℝ)+1
  have hn : (1:ℝ)≤N:=by dsimp [N]; linarith only [Nat.cast_nonneg p.n (α:=ℝ)]
  have hh : (1:ℝ)≤H:=by dsimp [H]; linarith only [Nat.cast_nonneg p.L (α:=ℝ)]
  have n0 : 0<N:=by linarith only [hn]
  have h0 : 0≤H:=by linarith only [hh]
  have low : 1≤Real.sqrt N:=(Real.one_le_sqrt).mpr hn
  have sL : Real.sqrt (p.L:ℝ)≤H := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨h0,?_⟩
    dsimp [H]
    nlinarith only [sq_nonneg (p.L:ℝ),Nat.cast_nonneg p.L (α:=ℝ)]
  have m : (paperM p.n p.depth:ℝ)≤(p.n:ℝ):=by exact_mod_cast (paperM_bounds p).2
  have nN : (p.n:ℝ)≤N:=by dsimp [N];linarith
  have sM := Real.sqrt_le_sqrt (m.trans nN)
  have size : (p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ)) ≤ N*(Real.sqrt N*H) := by
    rw [Real.sqrt_mul (by positivity : 0≤(paperM p.n p.depth:ℝ))]
    exact mul_le_mul nN (mul_le_mul sM sL (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) n0.le
  have low2 : (1:ℝ)≤Real.sqrt N*H:=by simpa using mul_le_mul low hh (by norm_num : (0:ℝ)≤1) (Real.sqrt_nonneg N)
  have base : N≤N*(Real.sqrt N*H):=by simpa using mul_le_mul_of_nonneg_left low2 n0.le
  have pw : N^((3:ℝ)/2)=N*Real.sqrt N:=by
    rw [show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add n0,Real.rpow_one,←Real.sqrt_eq_rpow]
  have hu : (u:ℝ) ≤ 65536*((p.n:ℝ)+(Ab:ℝ)+1) := by exact_mod_cast h
  change (u:ℝ) ≤ (2:ℝ)^24*N^((3:ℝ)/2)*H
  rw [pw]
  change (p.n:ℝ)+1≤N*(Real.sqrt N*H) at base
  linarith only [hu,amplitude,size,base,hn.trans (show N≤N*(Real.sqrt N*H) from base)]

end NLARootIndividualReference
end
