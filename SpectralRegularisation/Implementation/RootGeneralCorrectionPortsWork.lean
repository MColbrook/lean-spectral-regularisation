module

public import SpectralRegularisation.Implementation.RootGeneralGeneratorComposeWork
public import SpectralRegularisation.Implementation.RootGeneralOriginalCacheWork

@[expose] public section

/-! Load any fixed list of low kernel arguments from persistent address slots.
The program cost charges the zero literal and every copy. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootGeneralAuxiliaryProduct
  NLABalancedRecoveryStageSequence

def portMoves (ports : List (ℕ×ℕ)) : List Assignment :=
  .literal 30 0 :: ports.map (fun (d,k)=>.add d (128000+k) 30)

theorem port_frame (ports : List (ℕ×ℕ)) (small : ∀ p∈ports,p.1 < 128000)
    (s : MachineState) (i : ℕ) (hi : 128000 ≤ i) : (run (portMoves ports) s).indices i=s.indices i := by
  apply run_index_outside
  intro e he
  simp only [portMoves,List.mem_cons,List.mem_map] at he
  rcases he with rfl|⟨⟨d,k⟩,h,rfl⟩
  · simp only [destination];omega
  · have hv:=small (d,k) h
    change d < 128000 at hv
    simp only [destination];omega

theorem port_read (ports : List (ℕ×ℕ)) (small : ∀ p∈ports,p.1 < 128000)
    (safe : NLANaturalIndexSSA.Safe (portMoves ports)) (s : MachineState) (d k : ℕ) (p : (d,k)∈ports) :
    (run (portMoves ports) s).indices d=bank s k := by
  let f:=run (portMoves ports) s
  have eqs:=NLANaturalIndexSSA.run_equations (portMoves ports) safe s
  have zero : f.indices 30=0:=eqs (.literal 30 0) (by simp [portMoves])
  have cp : Assignment.add d (128000+k) 30∈portMoves ports := by
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    exact ⟨(d,k),p,rfl⟩
  have e:=eqs _ cp
  change f.indices d=f.indices (128000+k)+f.indices 30 at e
  rw [zero,Nat.add_zero] at e
  exact e.trans (port_frame ports small s (128000+k) (by omega))

def portProgram (ports : List (ℕ×ℕ)) (p : Program) : Program :=
  sequenceProgram (NLANaturalIndexCode.program (portMoves ports)) p

theorem charge_ports (ports : List (ℕ×ℕ)) (small : ∀ p∈ports,p.1 < 128000)
    (p : Program) (budget out : ℕ) (s : MachineState) (pc : s.pc=0) (ticks : ℕ) (f : MachineState)
    (h : Step p budget out {(run (portMoves ports) s) with pc:=0} f ticks) :
    Step (portProgram ports p) ((portMoves ports).length+1+budget) out s
      (relocateState (NLANaturalIndexCode.program (portMoves ports)).length f) ((portMoves ports).length+1+ticks) := by
  obtain ⟨ex,hh,_⟩:=NLANaturalIndexCode.program_correct (portMoves ports) s pc
  refine ⟨execute_sequence _ _ _ _ _ _ _ ex hh h.execution,halted_sequence _ _ _ h.halted,?_,?_,?_,?_⟩
  · have :=h.clock;omega
  · intro x hx
    exact (h.memory x hx).trans (congrFun (run_memory (portMoves ports) s) x)
  · intro i hi
    exact (h.indices i hi).trans (port_frame ports small s i hi)
  · intro i hi
    exact (h.reals i hi).trans (congrFun (run_reals (portMoves ports) s) i)

end NLARootGeneralGenerator
end
