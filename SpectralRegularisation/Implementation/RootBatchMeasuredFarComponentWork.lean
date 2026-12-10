module

public import SpectralRegularisation.Implementation.RootBatchMeasuredOffPoleCellWork
public import SpectralRegularisation.Implementation.RootBatchMeasuredDyadicTargetWork

@[expose] public section

/-! Error at the actual complex quotient cell at one far coordinate.
The explicit constant leaves room to add n nonempty groups. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANodewiseQuotient

theorem off_pole_group_error (N T : ℝ) (n2 : 2≤N) (budget : (2*N)^4≤T) :
    4*T*(4*(N*((T⁻¹)^8*(16*N*T)+2*(T⁻¹)^8)))≤1/(1000000*N^4) := by
  have np : 0<N:=by linarith
  have t1 : 1≤T:=le_trans (one_le_pow₀ (by linarith : 1≤2*N)) budget
  have tp : 0<T:=by linarith
  have six : ((2*N)^4)^6≤T^6:=pow_le_pow_left₀ (by positivity) budget 6
  have f : (2:ℝ)^5≤N^5:=pow_le_pow_left₀ (by norm_num) n2 _
  norm_num at f
  have p11 : N^11≤N^24:=pow_le_pow_right₀ (by linarith) (by decide)
  have quota : 288000000*N^6≤T^6:=by
    calc
      _ ≤ (16777216*32)*N^6:=by gcongr <;> norm_num
      _ ≤ (16777216*N^5)*N^6:=by gcongr
      _ = 16777216*N^11:=by ring
      _ ≤ 16777216*N^24:=by gcongr
      _ = ((2*N)^4)^6:=by ring
      _ ≤ _:=six
  have low : 2≤2*N*T:=by nlinarith only [mul_le_mul (show 1≤N by linarith) t1 (by norm_num : (0:ℝ)≤1) (by positivity : 0≤N)]
  have scale : 4*T*(4*(N*(T⁻¹^8*(16*N*T)+2*T⁻¹^8)))≤288*N^2/T^6:=by
    field_simp [tp.ne'];nlinarith only [low]
  apply scale.trans
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  simpa only [one_mul,show 288*N^2*(1000000*N^4)=288000000*N^6 by ring] using quota

theorem measured_far_component (s : MachineState) (pc : s.pc=0) (z pole : ℂ)
    (zw : complexWord s.memory (s.indices 16)=z) (pw : complexWord s.memory (s.indices 17)=pole)
    (zspan : s.indices 16+2≤s.indices 15) (pspan : s.indices 17+2≤s.indices 15) (distinct : z≠pole)
    (N T : ℝ) (n2 : 2≤N) (budget : (2*N)^4≤T) (far : ‖z-pole‖⁻¹≤4*T) (A B C D : ℝ)
    (errors : ∀ k : Fin 4, |fourWord s k.val-(![A,B,C,D] : Fin 4→ℝ) k|≤
      N*((T⁻¹)^8*(16*N*T)+2*(T⁻¹)^8)) :
    ∃ f,execute measuredOffPoleCell 37 s=some f ∧ Halted measuredOffPoleCell f ∧
      ‖complexWord f.memory (s.indices 18)-((((A-B:ℝ):ℂ)+((C+D:ℝ):ℂ)*Complex.I)/(z-pole))‖≤1/(1000000*N^4) ∧
      (∀ x,x<s.indices 15 → x<s.indices 18 → f.memory x=s.memory x) := by
  obtain ⟨f,ex,h,value,frame⟩:=off_pole_cell s pc z pole zw pw zspan pspan distinct
  have cell:=complex_product_error (z:=numeratorWord s) (A:=A) (B:=B) (C:=C) (D:=D) rfl rfl
    (errors 0) (errors 1) (errors 2) (errors 3)
  rw [sub_sub] at cell
  refine ⟨f,ex,h,?_,frame⟩
  rw [value]
  exact (far_division_error _ _ _ T _ cell far).trans (off_pole_group_error N T n2 budget)
end NLARootBatch.Packed
end
