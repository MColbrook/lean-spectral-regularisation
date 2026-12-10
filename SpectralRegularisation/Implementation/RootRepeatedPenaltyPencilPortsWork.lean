module

public import SpectralRegularisation.Implementation.RootRecurrentAdjustedPenaltyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootRecurrentPenalty
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLANaturalIndexCode
  NLARootLocalStagePotential NLABalancedRecoveryStageSequence NLARootReferenceContinuation

abbrev pencilPort (i : ℕ) := i∈[0,31,91010,110012,110013,110014,110015,118000,120001,120002,120003,120004]

/-- The coefficient program preserves the live inputs for the next exact
characteristic pencil, including its fitted coordinates and the eigenvalues. -/
theorem pencil_ports {p : Parameters} {s f : MachineState} {ticks : ℕ}
    (nd : s.indices 0=p.n) (delta : s.registers 90000=p.delta)
    (proxy : s.indices 118000+2*(p.n*p.n)≤s.indices 31)
    (u : s.indices 110014+2*p.n≤s.indices 31) (v : s.indices 110015+2*p.n≤s.indices 31)
    (ex : execute code ticks {s with pc:=0}=some f) (hh : Halted code f) :
    f.memory=s.memory ∧ (∀ i,pencilPort i → f.indices i=s.indices i) ∧ f.registers 106180=s.registers 106180 := by
  obtain ⟨col,row,err,dim,fr,level,mem,regs⟩:=bind_args s
  have n0:=dim.trans nd
  obtain ⟨g,eg,hg,h⟩:=NLARootDirectPenaltyPublished.program_correct (input s) rfl
    (by rw [regs,delta];exact p.delta_positive)
    (by rw [err,n0,fr];exact proxy) (by rw [col,n0,fr];exact u) (by rw [row,n0,fr];exact v)
  have init:=program_correct bind {s with pc:=0} rfl
  have run:=execute_sequence _ _ _ _ _ _ _ init.1 init.2.1 eg
  have halt:=halted_sequence (program bind) _ g hg
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ ex run hh halt).2
  rw [eq]
  refine ⟨h.memory.trans mem,?_,(h.registers 106180 (Or.inl (by decide)) (by decide) (by decide)).trans
    (congrFun regs _)⟩
  intro i hi
  change g.indices i=s.indices i
  simp only [pencilPort,List.mem_cons,List.not_mem_nil,or_false] at hi
  have outside : (i < 118003 ∨ 118200 ≤ i) := by omega
  rw [h.indices i outside]
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
end NLARootRecurrentPenalty
end
