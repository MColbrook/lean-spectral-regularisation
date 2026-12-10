module

public import SpectralRegularisation.Implementation.RootBatchPhysicalWorkingScaleWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

theorem scale_span_from_envelope (r H : ℝ) (e h : ℕ) (Hpos : 0<H) (cap : H≤(2:ℝ)^h)
    (floor : H⁻¹^e/2≤r) (ceil : r≤2*H^e) :
    (1/2:ℝ)^(h*e+2)<lowerLength r := by
  have he:=pow_le_pow_left₀ Hpos.le cap e
  rw [←pow_mul] at he
  let K:=(2:ℝ)^(h*e)
  have kp : 0<K:=by dsimp [K];positivity
  have inv : K⁻¹≤H⁻¹^e:=by rw [inv_pow];exact (inv_le_inv₀ kp (pow_pos Hpos _)).2 he
  have positive : 0<r:=lt_of_lt_of_le (by positivity : 0<H⁻¹^e/2) floor
  have sc : (1/2:ℝ)^(h*e+2)=1/(4*K):=by
    simp [K,one_div,pow_add,inv_pow];ring
  rw [sc];unfold lowerLength
  split_ifs
  · rw [one_div];apply (inv_lt_inv₀ (by positivity) positive).2
    change _ < 4*K
    linarith only [ceil, (show H^e≤K from he),kp]
  · have l : (1/(4*K):ℝ)<1/K/2:=by
      field_simp [kp.ne'];norm_num
    exact l.trans_le (by rw [one_div];linarith only [inv,floor])

theorem physical_scale_from_envelope (a : MachineState) (pc : a.pc=0) (h e : ℕ)
    (exp : a.indices 140=h*e+2) (H N V : ℝ) (hp : 0<H) (cap : H≤(2:ℝ)^h)
    (np : 0<N) (vp : 0≤V) (floor : H⁻¹^e≤N) (ceil : N≤H^e)
    (near : 399*N/400≤V ∧ V≤401*N/400)
    (bounds : 19*V^2/20≤a.memory (a.indices 132699) ∧ a.memory (a.indices 132699)≤21*V^2/20) :
    ∃ t f,execute selectedScaleCode t a=some f ∧ Halted selectedScaleCode f ∧
      t≤56*(Nat.clog 2 (h*e+2+6)+1)+38 ∧ N/2≤f.registers 132605 ∧ f.registers 132605≤2*N ∧
      (∀ x,x<a.indices 125 → f.memory x=a.memory x) := by
  let w:=a.memory (a.indices 132699)
  have vpos : 0<V:=by linarith only [near.1,np]
  have wpos : 0<w:=(by positivity : 0<19*V^2/20).trans_le bounds.1
  let r:=Real.sqrt w
  have rp : 0<r:=Real.sqrt_pos.mpr wpos
  have sq : r^2=w:=Real.sq_sqrt wpos.le
  obtain ⟨lo,hi⟩:=true_scale_window N r V np.le rp vp near w bounds
    (by rw [sq];linarith) (by rw [sq];linarith)
  exact physical_candidate_scale a pc _ exp N V np vp near bounds
    (scale_span_from_envelope r H e h hp cap (by linarith only [lo,floor]) (by linarith only [hi,ceil]))
end NLARootBatch.Packed
end
