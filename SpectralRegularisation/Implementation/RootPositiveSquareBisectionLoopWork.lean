module

public import SpectralRegularisation.Implementation.RootPositiveSquareBisectionProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootPositiveSquareBisectionProgram
open DeterministicSpectralRegularisation NLARootPositiveSquareBisection

theorem body_fields (q : ℝ) (j : ℕ) (s : MachineState)
    (hj : s.indices 1=j) (hq : s.registers 0=q)
    (hlo : s.registers 1=(bounds q j).1) (hhi : s.registers 2=(bounds q j).2) :
    (bodyResult s).indices 0=s.indices 0 ∧ (bodyResult s).indices 1=j+1 ∧
    (bodyResult s).indices 2=s.indices 2 ∧ (bodyResult s).registers 0=q ∧
    (bodyResult s).registers 3=s.registers 3 ∧
    (bodyResult s).registers 1=(bounds q (j+1)).1 ∧
    (bodyResult s).registers 2=(bounds q (j+1)).2 := by
  classical
  by_cases h : (NLARootPositiveSquareBisection.midpoint (bounds q j).1 (bounds q j).2)^2 < q
  <;> simp [bodyResult,bounds,bisect,hj,hq,hlo,hhi,h]

theorem remaining_loop (q : ℝ) (k j : ℕ) (s : MachineState)
    (hpc : s.pc=5) (hBits : s.indices 0=j+k) (hCounter : s.indices 1=j)
    (hOne : s.indices 2=1) (hHalf : s.registers 3=1/2) (hQ : s.registers 0=q)
    (hLo : s.registers 1=(bounds q j).1) (hHi : s.registers 2=(bounds q j).2) :
    ∃ f,execute bisectionProgram (7*k+1) s=some f ∧ Halted bisectionProgram f ∧
      f.indices 0=j+k ∧ f.indices 1=j+k ∧ f.registers 0=q ∧
      f.registers 1=(bounds q (j+k)).1 ∧ f.registers 2=(bounds q (j+k)).2 ∧
      f.memory=s.memory ∧ (∀ i,3 ≤ i → f.indices i=s.indices i) ∧
      (∀ i,6 ≤ i → f.registers i=s.registers i) := by
  induction k generalizing j s with
  | zero =>
    have he:=finish_execute s hpc (by omega)
    refine ⟨{s with pc:=13},he,?_,?_,?_,hQ,?_,?_,rfl,?_,?_⟩
    · exact halt_fetch
    · simpa using hBits
    · simpa using hCounter
    · simpa using hLo
    · simpa using hHi
    · intro i hi; rfl
    · intro i hi; rfl
  | succ k ih =>
    have hr:=body_execute s hpc (by omega) hOne hHalf
    obtain ⟨hB,hC,hO,hQ',hH,hL,hU⟩:=body_fields q j s hCounter hQ hLo hHi
    obtain ⟨f,he,hh,hb,hc,hq,hl,hu,hm,hn,hre⟩:=ih (j+1) (bodyResult s) rfl
      (by omega) hC (hO.trans hOne) (hH.trans hHalf) hQ' hL hU
    refine ⟨f,?_,hh,?_,?_,hq,?_,?_,hm.trans (body_memory s),?_,?_⟩
    · rw [show 7*(k+1)+1=7+(7*k+1) by omega,execute_add,hr]
      exact he
    · omega
    · omega
    · simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hl
    · simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hu
    · intro i hi
      exact (hn i hi).trans (body_indices_high s i hi)
    · intro i hi
      exact (hre i hi).trans (body_registers_high s i hi)

end NLARootPositiveSquareBisectionProgram
end
