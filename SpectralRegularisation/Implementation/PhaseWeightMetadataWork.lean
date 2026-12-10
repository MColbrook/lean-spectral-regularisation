module

public import SpectralRegularisation.Implementation.PhaseWeightPreparationWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseWeightMetadata
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPhaseWeightProgram NLAPhaseWeightLayout

structure Cache (radix K source A B : ℕ) (s : MachineState) : Prop where
  count : s.indices 40000=K
  source_eq : s.indices 40001=source
  arena : s.indices 40002=B
  zero : s.indices 40003=0
  budget : s.indices 40004=A
  taylor : s.indices 40005=taylorCount A
  padded : s.indices 40006=padCount K A
  output_count : s.indices 40007=outputCount K A
  g_pad : s.indices 40008=gPad A B
  taylor_pad : s.indices 40009=taylorPad K A B
  product : s.indices 40010=productBase K A B
  scratch : s.indices 40011=scratchBase K A B
  one : s.indices 40012=1
  two : s.indices 40013=2
  four : s.indices 40014=4
  scratch_factor : s.indices 40015=67*radix
  taylor_words : s.indices 40016=2*taylorCount A
  pad_words : s.indices 40017=2*padCount K A
  product_words : s.indices 40018=4*padCount K A
  scratch_words : s.indices 40019=67*radix*padCount K A
  front : s.indices 40020=workspaceEnd radix K A B

theorem layout_cache (radix K source A B : ℕ) (s : MachineState)
    (hK : s.indices 40000=K) (hS : s.indices 40001=source) (hB : s.indices 40002=B)
    (hZero : s.indices 40003=0) (hA : s.indices 17=A) (hT : s.indices 16=taylorCount A) :
    Cache radix K source A B (run (layoutAssignments radix) s) := by
  constructor <;> simp [layoutAssignments,run,applyAssignment,value,destination,hK,hS,hB,hZero,hA,hT,
    taylorCount,padCount,outputCount,gPad,taylorPad,productBase,scratchBase,workspaceEnd,
    Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] <;> omega

theorem layout_arguments (radix K source A B : ℕ) (s : MachineState)
    (hK : s.indices 40000=K) (hS : s.indices 40001=source) (hB : s.indices 40002=B)
    (hZero : s.indices 40003=0) (hA : s.indices 17=A) (hT : s.indices 16=taylorCount A) :
    (run (layoutAssignments radix) s).indices 0=padCount K A ∧
      (run (layoutAssignments radix) s).indices 1=K ∧
      (run (layoutAssignments radix) s).indices 16=source ∧
      (run (layoutAssignments radix) s).indices 17=gPad A B := by
  simp [layoutAssignments,run,applyAssignment,value,destination,hK,hS,hB,hZero,hA,hT,
    padCount,gPad,Nat.mul_comm]

theorem cache_transfer (radix K source A B : ℕ) (s t : MachineState)
    (h : Cache radix K source A B s) (hi : ∀ i : ℕ, 40000 ≤ i → t.indices i=s.indices i) :
    Cache radix K source A B t := by
  constructor
  · exact (hi 40000 (by decide)).trans h.count
  · exact (hi 40001 (by decide)).trans h.source_eq
  · exact (hi 40002 (by decide)).trans h.arena
  · exact (hi 40003 (by decide)).trans h.zero
  · exact (hi 40004 (by decide)).trans h.budget
  · exact (hi 40005 (by decide)).trans h.taylor
  · exact (hi 40006 (by decide)).trans h.padded
  · exact (hi 40007 (by decide)).trans h.output_count
  · exact (hi 40008 (by decide)).trans h.g_pad
  · exact (hi 40009 (by decide)).trans h.taylor_pad
  · exact (hi 40010 (by decide)).trans h.product
  · exact (hi 40011 (by decide)).trans h.scratch
  · exact (hi 40012 (by decide)).trans h.one
  · exact (hi 40013 (by decide)).trans h.two
  · exact (hi 40014 (by decide)).trans h.four
  · exact (hi 40015 (by decide)).trans h.scratch_factor
  · exact (hi 40016 (by decide)).trans h.taylor_words
  · exact (hi 40017 (by decide)).trans h.pad_words
  · exact (hi 40018 (by decide)).trans h.product_words
  · exact (hi 40019 (by decide)).trans h.scratch_words
  · exact (hi 40020 (by decide)).trans h.front

theorem cache_run (radix K source A B : ℕ) (s : MachineState) (args : List Assignment)
    (h : Cache radix K source A B s) (hSmall : ∀ a∈args,destination a<40000) :
    Cache radix K source A B (run args s) := by
  apply cache_transfer radix K source A B s _ h
  intro i hi
  apply run_index_outside
  intro a ha
  have hb:=hSmall a ha
  omega

theorem layout_index_frame (radix : ℕ) (s : MachineState) (i : ℕ) (hi : 40100 ≤ i) :
    (run (layoutAssignments radix) s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hw : ∀ a∈layoutAssignments radix,destination a≤40020 := by simp [layoutAssignments,destination]
  have hb:=hw a ha
  omega

end NLAPhaseWeightMetadata
