module

public import SpectralRegularisation.Implementation.AdjugateArgumentFramesWork

@[expose] public section

noncomputable section
namespace NLAAdjugateMaximumCallee
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAAdjugateProgram NLAAdjugateCache
open NLAAdjugateStage NLAAdjugateArgumentFrames NLAAdjugateMinorAlgebra NLARealRegisterFrames

theorem maximum_real_writes : programRealWritesBelow maximumProgram 5 := by
 simp [programRealWritesBelow,maximumProgram,NLAComplexArgmax.argmaxProgram,registerDestination]

theorem maximum_stage_pos (k source output : ℕ) (s : MachineState)
 (hp : s.pc=address 11) (h : StaticCache k source output s) (hk : 0<k) :
 ∃ ticks final q,execute adjugateProgram ticks s=some final ∧ final.pc=address 13 ∧
 ticks ≤ 12*(k*k)+11 ∧ q<k*k ∧ final.indices 4=q ∧
 final.registers 0=‖readComplex s.memory output q‖^2 ∧
 (∀ p<k*k,‖readComplex s.memory output p‖ ≤ ‖readComplex s.memory output q‖) ∧
 (∀ p<k*k,‖readComplex s.memory output p‖=‖readComplex s.memory output q‖ → q ≤ p) ∧
 final.memory=s.memory ∧ StaticCache k source output final ∧
 (∀ i,54000 ≤ i → final.indices i=s.indices i) ∧
 (∀ i,40 ≤ i → final.registers i=s.registers i) := by
 let a:=assignmentResult 11 12 maximumAssignments s
 have hArg : execute adjugateProgram 3 s=some a := by
  simpa [a,maximumAssignments] using assignments_execute 11 12 maximumAssignments (by decide) rfl s hp
 have hReady : a.indices 0=k*k ∧ a.indices 5=output := by
  simpa [a,assignmentResult,callResult,relocateState] using
   maximum_ready k source output {s with pc:=0} (static_pc k source output 0 s h)
 let initial : MachineState:={a with pc:=0}
 let value : ℕ → ℂ:=fun p=>readComplex s.memory output p
 have hmA : initial.memory=s.memory := assignment_memory 11 12 maximumAssignments s
 have hValues : ∀ p<k*k,initial.memory (output+2*p)=(value p).re ∧
  initial.memory (output+2*p+1)=(value p).im := by
  intro p hp
  constructor <;> simp [hmA,value,readComplex]
 obtain ⟨tm,u,q,he,hh,ht,hq,hindex,hvalue,hmax,htie,hmem,hcount,hbase,hind,hr⟩:=
  NLAComplexArgmax.argmax_correct (k*k) output (Nat.mul_pos hk hk) value initial rfl hReady.1 hReady.2 hValues
 have heCall:=execute_call 12 13 maximumProgram (by decide) rfl a u rfl tm he hh
 let final:=callResult 12 13 u
 have hiFinal : ∀ i,54000 ≤ i → final.indices i=s.indices i := by
  intro i hi
  exact (hind i (by omega)).trans (result_indices 11 12 maximumAssignments (by simp) s i hi)
 have hrFinal : ∀ i,40 ≤ i → final.registers i=s.registers i := by
  intro i hi
  exact (hr i (by omega)).trans (congrFun (assignment_reals 11 12 maximumAssignments s) i)
 have hex : execute adjugateProgram (3+(tm+1)) s=some final := by
  rw [execute_add,hArg,Option.bind_some]
  exact heCall
 refine ⟨3+(tm+1),final,q,hex,rfl,by omega,hq,hindex,hvalue,hmax,htie,?_,
  static_transfer k source output s final h hiFinal,hiFinal,hrFinal⟩
 funext x
 exact (congrFun hmem x).trans (congrFun hmA x)

theorem maximum_stage_zero (source output : ℕ) (s : MachineState)
 (hp : s.pc=address 11) (h : StaticCache 0 source output s) :
 ∃ ticks final,execute adjugateProgram ticks s=some final ∧ final.pc=address 13 ∧
 ticks ≤ 11 ∧ final.indices 4=0 ∧ final.registers 0=0 ∧ final.memory=s.memory ∧
 StaticCache 0 source output final ∧
 (∀ i,54000 ≤ i → final.indices i=s.indices i) ∧
 (∀ i,40 ≤ i → final.registers i=s.registers i) := by
 let a:=assignmentResult 11 12 maximumAssignments s
 have hArg : execute adjugateProgram 3 s=some a := by
  simpa [a,maximumAssignments] using assignments_execute 11 12 maximumAssignments (by decide) rfl s hp
 have hReady : a.indices 0=0 ∧ a.indices 5=output := by
  simpa [a,assignmentResult,callResult,relocateState] using
   maximum_ready 0 source output {s with pc:=0} (static_pc 0 source output 0 s h)
 let initial : MachineState:={a with pc:=0}
 let value : ℕ → ℂ:=fun p=>readComplex s.memory output p
 obtain ⟨tm,u,he,hh,ht,hindex,hvalue,hmem⟩:=NLAComplexArgmax.argmax_empty output value initial rfl hReady.1 hReady.2
 have heCall:=execute_call 12 13 maximumProgram (by decide) rfl a u rfl tm he hh
 have hind:=execute_keeps_large_indices maximumProgram 7 tm initial u NLAComplexArgmax.argmaxProgram_index_writes he
 have hr:=execute_keeps_large_reals maximumProgram 5 tm initial u maximum_real_writes he
 let final:=callResult 12 13 u
 have hiFinal : ∀ i,54000 ≤ i → final.indices i=s.indices i := by
  intro i hi
  exact (hind i (by omega)).trans (result_indices 11 12 maximumAssignments (by simp) s i hi)
 have hrFinal : ∀ i,40 ≤ i → final.registers i=s.registers i := by
  intro i hi
  exact (hr i (by omega)).trans (congrFun (assignment_reals 11 12 maximumAssignments s) i)
 have hmA : initial.memory=s.memory := assignment_memory 11 12 maximumAssignments s
 have hex : execute adjugateProgram (3+(tm+1)) s=some final := by
  rw [execute_add,hArg,Option.bind_some]
  exact heCall
 refine ⟨3+(tm+1),final,hex,rfl,by omega,hindex,hvalue,?_,
  static_transfer 0 source output s final h hiFinal,hiFinal,hrFinal⟩
 funext x
 exact (congrFun hmem x).trans (congrFun hmA x)

end NLAAdjugateMaximumCallee
end
