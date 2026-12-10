module

public import SpectralRegularisation.Implementation.RootBatchPackedSignQuantizerWork

@[expose] public section

/-! The integer output of the physical quantizer is the unique signed
mesh cell. Its magnitude bound is inherited from the true input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

def meshInt (x e : ℝ) : ℤ := ⌊x/e⌋

theorem mesh_unique (x e : ℝ) (d : ℤ) (ep : 0<e) (low : (d:ℝ)*e≤x) (high : x<(d:ℝ)*e+e) :
    meshInt x e=d := by
  apply Int.floor_eq_iff.mpr
  refine ⟨(le_div_iff₀ ep).2 low,(div_lt_iff₀ ep).2 ?_⟩
  nlinarith only [high]

theorem signed_mesh_component (s : MachineState) (pc : s.pc=0) (bits H : ℕ) (x e : ℝ)
    (kb : s.indices 131012=bits) (input : s.registers 131026=x) (mesh : s.registers 131027=e)
    (shift : s.registers 131028=(H:ℝ)) (radix : s.registers 131029=(2:ℝ)^bits) (ep : 0<e)
    (db : 2*H<2^bits) (inside : -(H:ℝ)*e≤x ∧ x≤(H:ℝ)*e) :
    ∃ (t : ℕ) (f : MachineState),execute quant t s=some f ∧ Halted quant f ∧ t≤7*bits+15 ∧
      f.registers 131030=(meshInt x e:ℝ) ∧ f.registers 131031=(meshInt x e:ℝ)*e ∧
      -((H:ℕ):ℤ)≤meshInt x e ∧ meshInt x e≤(H:ℤ) ∧ |x-(meshInt x e:ℝ)*e|≤e ∧ f.memory=s.memory ∧
      (∀ i,3 ≤ i → i≠131020 → f.indices i=s.indices i) ∧
      (∀ i,5 ≤ i → (i<131030 ∨ 131033 ≤ i) → f.registers i=s.registers i) := by
  have dbl : 2*(H:ℝ)<(2:ℝ)^bits:=by exact_mod_cast db
  have high : x+H*e<(2:ℝ)^bits*e:=by nlinarith only [inside.2,mul_lt_mul_of_pos_right dbl ep]
  obtain ⟨d,t,f,ex,h,c,val,round,lh,_,down,up,mem,ix,reg⟩:=quant_component s pc bits H x e kb input mesh shift
    radix ep (by linarith [inside.1]) high
  have eq:=mesh_unique x e d ep down up
  rw [eq]
  have dh : (d:ℝ)≤H:=(mul_le_mul_iff_left₀ ep).mp (down.trans inside.2)
  exact ⟨t,f,ex,h,c,val,round,lh,by exact_mod_cast dh,by rw [abs_of_nonneg (by linarith)];linarith,mem,ix,reg⟩

end NLARootBatch.Packed
end
