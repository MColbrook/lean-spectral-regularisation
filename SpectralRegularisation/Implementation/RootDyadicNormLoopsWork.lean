module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.RootDyadicNormPhasesWork

@[expose] public section

/-! Bounded execution of the two actual scaling loops.
The natural p is a proof witness for a numerical range; the program neither
receives nor reads p. Every loop transfer and comparison is charged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDyadicNormEstimate
open DeterministicSpectralRegularisation

theorem norm_grow_loop (p : ℕ) (initial : MachineState) (d : ℝ) (hd : 0<d)
    (hcap : initial.registers 0 ≤ d^2*(4:ℝ)^p) :
    ∃ ticks e, execute normProgram ticks (atScale initial 7 d)
      =some (atScale initial 11 e) ∧ ticks ≤ 4*p+1 ∧ 0<e ∧
      initial.registers 0 ≤ e^2 ∧ (e=d ∨ e^2 < 4*initial.registers 0) := by
  induction p generalizing d with
  | zero =>
    have hx : initial.registers 0 ≤ d^2 := by simpa using hcap
    exact ⟨1,d,norm_grow_exit initial d hx,by omega,hd,hx,Or.inl rfl⟩
  | succ p ih =>
    by_cases hx : initial.registers 0 ≤ d^2
    · exact ⟨1,d,norm_grow_exit initial d hx,by omega,hd,hx,Or.inl rfl⟩
    · have hg : d^2 < initial.registers 0 := lt_of_not_ge hx
      have hcap' : initial.registers 0 ≤ (2*d)^2*(4:ℝ)^p := by
        calc
          _ ≤ d^2*(4:ℝ)^(p+1) := hcap
          _ = (2*d)^2*(4:ℝ)^p := by rw [pow_succ]; ring
      obtain ⟨ticks,e,he,ht,hepos,hxe,hed⟩ :=
        ih (2*d) (by positivity) hcap'
      refine ⟨4+ticks,e,?_,by omega,hepos,hxe,?_⟩
      · rw [execute_add,norm_grow_body initial d hg]
        exact he
      · right
        rcases hed with heq | hup
        · rw [heq]
          nlinarith
        · exact hup

theorem norm_shrink_loop (p : ℕ) (initial : MachineState) (d : ℝ) (hd : 0<d)
    (hlower : initial.registers 0 ≤ d^2)
    (hcap : d^2 ≤ (4:ℝ)^p*(4*initial.registers 0)) :
    ∃ ticks e, execute normProgram ticks (atScale initial 11 d)
      =some (atScale initial 15 e) ∧ ticks ≤ 4*p+1 ∧ 0<e ∧
      initial.registers 0 ≤ e^2 ∧ e^2 ≤ 4*initial.registers 0 := by
  induction p generalizing d with
  | zero =>
    have hx : d^2 ≤ 4*initial.registers 0 := by simpa using hcap
    exact ⟨1,d,(norm_finish initial d hx).1,by omega,hd,hlower,hx⟩
  | succ p ih =>
    by_cases hx : d^2 ≤ 4*initial.registers 0
    · exact ⟨1,d,(norm_finish initial d hx).1,by omega,hd,hlower,hx⟩
    · have hg : 4*initial.registers 0 < d^2 := lt_of_not_ge hx
      have hlower' : initial.registers 0 ≤ (d/2)^2 := by nlinarith
      have hcap' : (d/2)^2 ≤ (4:ℝ)^p*(4*initial.registers 0) := by
        rw [pow_succ (4:ℝ) p] at hcap
        nlinarith
      obtain ⟨ticks,e,he,ht,hepos,hxe,hu⟩ :=
        ih (d/2) (div_pos hd (by norm_num)) hlower' hcap'
      refine ⟨4+ticks,e,?_,by omega,hepos,hxe,hu⟩
      rw [execute_add,norm_shrink_body initial d hg]
      exact he

end NLARootDyadicNormEstimate
end
