module

public import SpectralRegularisation.Implementation.BalancedRecoveryFactorProgramWork
public import SpectralRegularisation.Implementation.BalancedRecoveryReserveWork

@[expose] public section

/-! Minimal charged frontier reserve preserves the complete strict output and
makes BOTH actual factor spans available to subsequent child normalization. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryReservedOutput
open Polynomial DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
  NLABalancedRecoveryFactorProgram NLABalancedRecoveryFactorOutput

def recoveryProgram (radix power : ℕ) : Program :=
  sequenceProgram (factorProgram radix power) NLABalancedRecoveryReserve.reserveProgram

theorem append_reserve (radix power m k bits tag psrc B ticks : ℕ)
    (p q : ℂ[X]) (c : ℂ) (s u : MachineState)
    (hRun : execute (factorProgram radix power) ticks s=some u)
    (hHalt : Halted (factorProgram radix power) u)
    (O : Output m k bits tag psrc B p q c s u) :
    ∃ total final,execute (recoveryProgram radix power) total s=some final ∧
      Halted (recoveryProgram radix power) final ∧ total ≤ ticks+13 ∧
      Output m k bits tag psrc B p q c s final ∧
      final.indices 16+2*(k+1) ≤ final.indices 18 ∧
      final.indices 17+2*(m-k+1) ≤ final.indices 18 := by
  obtain ⟨tr,v,hRRun,hRHalt,hRClock,hR18,hR03,hR44,hRFront,hFSpan,hGSpan,hMem,hReal,hIdx⟩:=
    NLABalancedRecoveryReserve.reserveProgram_correct {u with pc:=0} rfl
  have idx (i : ℕ) (hi : i∉[18,32003,32035,32036,32037,32038,32044]) : v.indices i=u.indices i := hIdx i hi
  have core : Core m k bits tag psrc B p q c s v := by
    refine {
      count:=(idx 0 (by decide)).trans O.core.count
      degree_arg:=(idx 32000 (by decide)).trans O.core.degree_arg
      factor_degree_arg:=(idx 32009 (by decide)).trans O.core.factor_degree_arg
      bits_arg:=(idx 32010 (by decide)).trans O.core.bits_arg
      original_arg:=(idx 33302 (by decide)).trans O.core.original_arg
      cached_tag:=(idx 32039 (by decide)).trans O.core.cached_tag
      inner_arg:=?_,outer_arg:=?_,inner_count:=?_,outer_count:=?_
      frontier_arg:=hR44,arena_arg:=hR03
      inner_monic:=O.core.inner_monic,inner_degree:=O.core.inner_degree
      outer_monic:=O.core.outer_monic,outer_degree:=O.core.outer_degree
      inner_words:=?_,outer_words:=?_,inner_roots:=O.core.inner_roots,outer_roots:=O.core.outer_roots
      residual:=O.core.residual,centre:=?_,memory_frame:=?_,parent_frame:=?_,index_frame:=?_,real_frame:=?_ }
    · rw [idx 32040 (by decide),idx 16 (by decide)];exact O.core.inner_arg
    · rw [idx 32041 (by decide),idx 17 (by decide)];exact O.core.outer_arg
    · exact (idx 32042 (by decide)).trans O.core.inner_count
    · exact (idx 32043 (by decide)).trans O.core.outer_count
    · intro i hi;rw [hMem,idx 16 (by decide)];exact O.core.inner_words i hi
    · intro i hi;rw [hMem,idx 17 (by decide)];exact O.core.outer_words i hi
    · rw [hReal];exact O.core.centre
    · intro x hx;rw [hMem];apply O.core.memory_frame x
      change u.indices 18 ≤ v.indices 18 at hRFront
      omega
    · intro i hi;rw [idx i (by
        simp [parentIndices] at hi
        rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
      exact O.core.parent_frame i hi
    · intro i hi;rw [idx i (by
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];omega)]
      exact O.core.index_frame i hi
    · intro i hi;rw [hReal];exact O.core.real_frame i hi
  have out : Output m k bits tag psrc B p q c s v :=
    ⟨core,(idx 32002 (by decide)).trans O.source_arg,(idx 32011 (by decide)).trans O.tag_arg⟩
  have hAll:=execute_sequence (factorProgram radix power) NLABalancedRecoveryReserve.reserveProgram
    s u v ticks tr hRun hHalt hRRun
  have hStop:=halted_sequence (factorProgram radix power) NLABalancedRecoveryReserve.reserveProgram v hRHalt
  refine ⟨ticks+1+tr,relocateState (factorProgram radix power).length v,hAll,hStop,by omega,?_,?_,?_⟩
  · simpa only [relocateState] using Output.pc_transfer out s.pc ((factorProgram radix power).length+v.pc)
  · change v.indices 16+2*(k+1) ≤ v.indices 18
    rwa [core.inner_count] at hFSpan
  · change v.indices 17+2*(m-k+1) ≤ v.indices 18
    rwa [core.outer_count] at hGSpan

end NLABalancedRecoveryReservedOutput
end
