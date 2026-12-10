module

public import SpectralRegularisation.Implementation.AdjugateMinorLoopWork

@[expose] public section

noncomputable section
namespace NLAAdjugateMinorExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAAdjugateMinorProgram NLAAdjugateMinorAlgebra NLAAdjugateMinorCache
open NLAAdjugateMinorControl NLAAdjugateMinorStage NLAAdjugateMinorInvariant NLAAdjugateMinorLoop

theorem minorProgram_correct (k source output deletedRow deletedCol : ℕ) (s : MachineState)
 (hk : 0<k) (hdR : deletedRow<k) (hdC : deletedCol<k)
 (hSep : source+2*k*k ≤ output) (hp : s.pc=0)
 (h0 : s.indices 0=k) (h1 : s.indices 1=deletedRow) (h2 : s.indices 2=deletedCol)
 (h15 : s.indices 15=source) (h16 : s.indices 16=output) :
 ∃ ticks final,execute batchProgram ticks s=some final ∧ Halted batchProgram final ∧
 ticks ≤ 100*(k+1)^2 ∧ final.indices 0=k-1 ∧ final.indices 15=output ∧
 final.indices 16=output+2*((k-1)*(k-1)) ∧
 matrixWords final.memory output (k-1)=minorWords s.memory source (k-1) deletedRow deletedCol ∧
 (∀ x,x<output ∨ output+2*((k-1)*(k-1)) ≤ x → final.memory x=s.memory x) ∧
 (∀ i,52100 ≤ i → final.indices i=s.indices i) ∧
 (∀ i,32 ≤ i → final.registers i=s.registers i) := by
 obtain ⟨a,hea,hpa,hca,hma,hra,hia⟩:=setup_execute k source output deletedRow deletedCol s hp h0 h1 h2 h15 h16
 have hA : Invariant k source output deletedRow deletedCol s 0 a := by
  refine ⟨hca,?_,?_,hia,?_⟩
  · intro u hu;omega
  · intro x hx;exact congrFun hma x
  · intro i hi;exact congrFun hra i
 obtain ⟨ticks,b,heb,hpb,ht,hB⟩:=loop_execute k source output deletedRow deletedCol 0 s a hpa hA
  hk hdR hdC (by omega) hSep
 let c:=assignmentResult 10 11 returnAssignments b
 have hec : execute batchProgram 7 b=some c := by
  simpa [c,returnAssignments] using assignments_execute 10 11 returnAssignments (by decide) rfl b hpb
 have hReady : c.indices 0=k-1 ∧ c.indices 15=output ∧ c.indices 16=output+2*((k-1)*(k-1)) := by
  simpa [c,assignmentResult,callResult,relocateState] using
   return_ready k source output deletedRow deletedCol (k-1) {b with pc:=0}
    (cached_pc k source output deletedRow deletedCol (k-1) 0 b hB.cached)
 have hex : execute batchProgram (11+(ticks+7)) s=some c := by
  rw [execute_add,hea,Option.bind_some,execute_add,heb,Option.bind_some]
  exact hec
 have hCMemory : c.memory=b.memory := assignment_memory 10 11 returnAssignments b
 refine ⟨11+(ticks+7),c,hex,program_halted c rfl,?_,hReady.1,hReady.2.1,hReady.2.2,?_,?_,?_,?_⟩
 · have hP : k-1 ≤ k := Nat.sub_le _ _
   have hPP : (k-1)*(k-1) ≤ k*k := Nat.mul_le_mul hP hP
   simp only [Nat.sub_zero] at ht
   nlinarith
 · have hK : k-1+1=k := by omega
   ext i j
   have hw:=hB.completed i.val i.isLt j.val j.isLt
   simpa only [matrixWords,minorWords,hK,hCMemory] using hw
 · intro x hx
   exact (congrFun hCMemory x).trans (hB.memoryFrame x hx)
 · intro i hi
   exact (assignment_high 10 11 returnAssignments (Or.inr (Or.inr (Or.inr rfl))) b i hi).trans
    (hB.indexFrame i hi)
 · intro i hi
   exact (congrFun (assignment_reals 10 11 returnAssignments b) i).trans (hB.realFrame i hi)

end NLAAdjugateMinorExecution
end
