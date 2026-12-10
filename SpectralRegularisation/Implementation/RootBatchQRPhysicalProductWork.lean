module

public import SpectralRegularisation.Implementation.RootBatchQRPackedErrorWork
public import SpectralRegularisation.Implementation.RootBatchMeasuredTriangularBlockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient
def qrWords (f : MachineState) (ptr rows : ℕ) : EuclideanSpace ℂ (Fin rows):=WithLp.toLp 2 (fun i=>complexWord f.memory (ptr+2*i.val))
def qrExactProduct (a : MachineState) (rows w : ℕ) (mat : Bool→ℕ→ℕ→ℝ) : EuclideanSpace ℂ (Fin rows):=
  WithLp.toLp 2 (fun i=>trueComplexProduct a w mat i.val)

/-- Four actual signed products in RAM and a counted assembly traverse compute
one ordinary complex QR product. Width or height zero are permitted. -/
theorem qr_packed_product {N b rows w : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (a : MachineState) (pc : a.pc=0) (scene : ComplexGroup a N (8*b) rows w mat)
    (start : a.indices 132752=0) (one : a.indices 132758=1) (scale : a.registers 132799=1)
    (height : rows≤N) (budget : (2*N)^4≤2^b) :
    ∃ t f,execute packedBlockProgram t a=some f ∧ Halted packedBlockProgram f ∧
      t≤4*(w*(7*(26*(8*b))+37)+rows*(7*(26*(8*b))+27)+34)+30*rows+2 ∧
      f.indices 31=a.indices 31+4*(w+rows) ∧
      (∀ i<rows,‖complexWord f.memory (f.indices 31+2*i)-trueComplexProduct a w mat i‖≤(groupScale b)⁻¹^30) ∧
      ‖qrWords f (f.indices 31) rows-qrExactProduct a rows w mat‖≤(groupScale b)⁻¹^20 ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) :=by
  obtain ⟨t,f,go,hh,cost,top,computed,kept⟩:=packed_block a pc scene start one
  have n1:=scene.parameters.positive
  have bound:=qr_component_tolerance N b n1 budget
  have cell (i : ℕ) (hi : i<rows) : ‖complexWord f.memory (f.indices 31+2*i)-trueComplexProduct a w mat i‖≤(groupScale b)⁻¹^30:=by
    obtain ⟨v,hv,err⟩:=computed i hi
    rw [hv,scale];simpa using err.trans bound
  refine ⟨t,f,go,hh,cost,top,cell,?_,kept⟩
  let s:=groupScale b
  have ns : (rows:ℝ)≤s:=by
    have leN : N≤2^b:=le_trans (by nlinarith [Nat.le_pow (by omega : 0<4) (a:=2*N)]) budget
    dsimp [s,groupScale];exact_mod_cast height.trans leN
  have sp : 1≤s:=by dsimp [s,groupScale];exact_mod_cast (Nat.one_le_two_pow (n:=b))
  have pos : 0<s:=by linarith
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin rows,(s⁻¹^30)^2:=Finset.sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (cell i.val i.isLt) 2)
    _ = rows*(s⁻¹^30)^2 :=by simp
    _ ≤ s^20*(s⁻¹^30)^2:=by gcongr;exact ns.trans (by simpa using pow_le_pow_right₀ sp (show 1≤20 by decide))
    _ = (s⁻¹^20)^2 :=by field_simp [ne_of_gt pos]
end NLARootBatch.Packed
end
