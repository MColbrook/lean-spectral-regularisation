module

public import SpectralRegularisation.Implementation.RootSeedHessenbergStepExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation

theorem stepProgram_correct_fixed {n : ℕ} (s : MachineState) (hn : s.indices 0=n)
    (hpc : s.pc=0) (p q col : Fin n)
    (hp : s.indices 20=p.val) (hq : s.indices 21=q.val) (hcol : s.indices 19=col.val)
    (hpq : p ≠ q) (hci : col ≠ p) (hcj : col ≠ q)
    (hHU : s.indices 16+2*(n*n) ≤ s.indices 15 ∨ s.indices 15+2*(n*n) ≤ s.indices 16)
    (hHV : s.indices 17+2*(n*n) ≤ s.indices 15 ∨ s.indices 15+2*(n*n) ≤ s.indices 17)
    (hUV : s.indices 17+2*(n*n) ≤ s.indices 16 ∨ s.indices 16+2*(n*n) ≤ s.indices 17) :
    ∃t f, execute stepProgram t s=some f ∧ Halted stepProgram f ∧
      t ≤ 180*n+7*s.indices 18+224 ∧ StepOutput n s f p q col := by
  subst n
  exact stepProgram_correct s hpc p q col hp hq hcol hpq hci hcj hHU hHV hUV

theorem stepProgram_in_caller_fixed {n : ℕ} (before after : Program) (stop : Instruction)
    (s : MachineState) (hn : s.indices 0=n) (hpc : s.pc=before.length) (p q col : Fin n)
    (hp : s.indices 20=p.val) (hq : s.indices 21=q.val) (hcol : s.indices 19=col.val)
    (hpq : p ≠ q) (hci : col ≠ p) (hcj : col ≠ q)
    (hHU : s.indices 16+2*(n*n) ≤ s.indices 15 ∨ s.indices 15+2*(n*n) ≤ s.indices 16)
    (hHV : s.indices 17+2*(n*n) ≤ s.indices 15 ∨ s.indices 15+2*(n*n) ≤ s.indices 17)
    (hUV : s.indices 17+2*(n*n) ≤ s.indices 16 ∨ s.indices 16+2*(n*n) ≤ s.indices 17) :
    ∃t f, execute (embedProgram before stepProgram after stop) t s=some f ∧
      (embedProgram before stepProgram after stop)[f.pc]?=some stop ∧
      t ≤ 180*n+7*s.indices 18+224 ∧ StepOutput n s f p q col := by
  obtain ⟨t,u,he,hh,ht,hout⟩:=stepProgram_correct_fixed {s with pc:=0} hn rfl p q col
    hp hq hcol hpq hci hcj hHU hHV hUV
  have he':=embedProgram_execute before stepProgram after stop t {s with pc:=0} u he
  have hEntry : relocateState before.length {s with pc:=0}=s := by
    cases s; simp_all [relocateState]
  rw [hEntry] at he'
  refine ⟨t,relocateState before.length u,he',
    embedProgram_halt_target before stepProgram after stop u hh,ht,?_⟩
  exact ⟨hout.count,hout.hbase,hout.ubase,hout.vbase,hout.bits,hout.column,hout.first,hout.second,
    hout.left_inverse,hout.right_inverse,hout.left_norm,hout.right_norm,
    hout.embedded_left_inverse,hout.embedded_right_inverse,hout.embedded_left_norm,hout.embedded_right_norm,
    hout.hmatrix,hout.umatrix,hout.vmatrix,hout.annihilated,hout.outside,hout.indices,hout.reals⟩

end NLARootSeedHessenbergPair
end
