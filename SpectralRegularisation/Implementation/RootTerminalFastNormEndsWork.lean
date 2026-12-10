module

public import SpectralRegularisation.Implementation.RootTerminalFastNormStepsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalFastNorm
open DeterministicSpectralRegularisation

structure NormFrame (s f : MachineState) : Prop where
  same_mem : f.memory=s.memory
  same_indices : f.indices=s.indices
  input : f.registers 0=s.registers 0
  same_real : ∀ i : ℕ, 8 ≤ i → f.registers i = s.registers i

theorem NormFrame.trans {s m f : MachineState} (h : NormFrame s m) (g : NormFrame m f) :
    NormFrame s f :=
  ⟨g.same_mem.trans h.same_mem,g.same_indices.trans h.same_indices,g.input.trans h.input,
    fun i hi=>(g.same_real i hi).trans (h.same_real i hi)⟩

theorem SearchFrame.norm {s f : MachineState} (h : SearchFrame s f) : NormFrame s f :=
  ⟨h.same_mem,h.same_indices,h.same_real 0 (by decide) (by decide) (by decide) (by decide),
    fun i hi=>h.same_real i (by omega) (by omega) (by omega) (by omega)⟩

def magnitude (x : ℝ) := if 1≤x then x else x⁻¹
def estimate (x d : ℝ) := if 1≤x then 2*d else d⁻¹

theorem begin_search (s : MachineState) (pc : s.pc=0) (pos : 0<s.registers 0) :
    ∃ f, execute searchProgram 5 s=some f ∧ f.pc=6 ∧
      f.registers 1=1 ∧ f.registers 2=magnitude (s.registers 0) ∧
      f.registers 6=1 ∧ f.registers 7=2 ∧ NormFrame s f := by
  let r:=Function.update (Function.update (Function.update s.registers 6 1) 7 2) 1 1
  let t:={s with pc:=6,registers:=Function.update r 2 (magnitude (s.registers 0))}
  refine ⟨t,?_,rfl,?_,?_,?_,?_,rfl,rfl,?_,?_⟩
  · by_cases h : 1≤s.registers 0
    · simp [t,r,magnitude,h,searchProgram,execute,step,pc,not_lt.mpr h]
    · simp [t,r,magnitude,h,searchProgram,execute,step,pc,lt_of_not_ge h,pos.ne']
  · simp [t,r]
  · simp [t]
  · simp [t,r]
  · simp [t,r]
  · simp [t,r]
  · intro i hi
    simp [t,r,Function.update_of_ne (by omega : i≠1),Function.update_of_ne (by omega : i≠2),
      Function.update_of_ne (by omega : i≠6),Function.update_of_ne (by omega : i≠7)]

theorem end_search (s : MachineState) (pc : s.pc=16) (one : s.registers 6=1)
    (two : s.registers 7=2) (pos : 0<s.registers 1) :
    ∃ f, execute searchProgram 2 s=some f ∧ Halted searchProgram f ∧
      f.registers 1=estimate (s.registers 0) (s.registers 1) ∧ NormFrame s f := by
  let t:={s with pc:=19,registers:=Function.update s.registers 1 (estimate (s.registers 0) (s.registers 1))}
  refine ⟨t,?_,rfl,?_,rfl,rfl,?_,?_⟩
  · by_cases h : 1≤s.registers 0
    · simp [t,estimate,h,searchProgram,execute,step,pc,one,two,not_lt.mpr h,mul_comm]
    · simp [t,estimate,h,searchProgram,execute,step,pc,one,lt_of_not_ge h,pos.ne']
  · simp [t]
  · simp [t]
  · intro i hi; simp [t,Function.update_of_ne (by omega : i≠1)]

theorem magnitude_window {x : ℝ} {b : ℕ} (pos : 0<x) (upper : x≤(4:ℝ)^b)
    (lower : 1≤(4:ℝ)^b*x) :
    1≤magnitude x ∧ magnitude x<NLAIndividualReferenceSelectorPowerMath.powerValue (Nat.clog 2 (b+1)) := by
  have strict : (4:ℝ)^b < NLAIndividualReferenceSelectorPowerMath.powerValue (Nat.clog 2 (b+1)) := by
    apply pow_lt_pow_right₀ (by norm_num)
    exact (Nat.lt_succ_self _).trans_le (Nat.le_pow_clog (by decide) _)
  by_cases h : 1≤x
  · simpa [magnitude,h] using And.intro h (upper.trans_lt strict)
  · rw [magnitude,if_neg h]
    refine ⟨(one_le_inv₀ pos).2 (le_of_not_ge h),lt_of_le_of_lt ?_ strict⟩
    rw [inv_eq_one_div,div_le_iff₀ pos];exact lower

theorem estimate_bounds {x d : ℝ} (pos : 0<x) (dp : 0<d) (lo : d^2≤magnitude x)
    (hi : magnitude x<4*d^2) :
    0<estimate x d ∧ x≤(estimate x d)^2 ∧ (estimate x d)^2≤4*x := by
  by_cases h : 1≤x
  · simp only [magnitude,estimate,if_pos h] at *
    exact ⟨by positivity,by nlinarith only [hi],by nlinarith only [lo]⟩
  · simp only [magnitude,estimate,if_neg h,inv_pow] at *
    refine ⟨inv_pos.mpr dp,?_,?_⟩
    · rw [inv_eq_one_div,le_div_iff₀ (sq_pos_of_pos dp)]
      rw [inv_eq_one_div,le_div_iff₀ pos] at lo
      simpa [mul_comm] using lo
    · rw [inv_eq_one_div,div_le_iff₀ (sq_pos_of_pos dp)]
      rw [inv_eq_one_div,div_lt_iff₀ pos] at hi
      nlinarith only [hi]

#print axioms begin_search
#print axioms end_search
end NLARootTerminalFastNorm
end
