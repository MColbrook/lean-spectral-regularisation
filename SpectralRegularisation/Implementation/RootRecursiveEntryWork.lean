module

public import SpectralRegularisation.Implementation.RootRecursiveBasePathWork

@[expose] public section

/-! Actual nonbase entry path of the single fixed root program.
The requested coefficient precision is raised by the charged floor kernel,
the parent live root output is reserved by four Nat operations, and the
small/large branch is executed. Memory and reals are wholly unchanged.
No split query, prepared polynomial, allocation or future trace is an input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursiveEntry
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootRecursiveCoreProgram NLARootRecursiveCoreControl
  NLARootRecursiveBasePath NLARootStableResult

theorem nonbase_entry (m bits arena : ℕ) (hm : 2 ≤ m)
    (initial : MachineState) (hpc : initial.pc=label 4 2 0)
    (hM : initial.indices 0=m) (hBits : initial.indices 4500=bits)
    (hArena : initial.indices 17=arena) :
    ∃ ticks final,execute fixedProgram ticks initial=some final ∧ ticks ≤ 15 ∧
      final.pc=label 4 2 (if m ≤ 200 then 5 else 6) ∧
      final.indices 0=m ∧ final.indices 4500=effectiveRequest m bits ∧
      final.indices 17=arena+2*m ∧ final.indices 15=initial.indices 15 ∧
      final.indices 5=initial.indices 5 ∧ final.indices 33000=initial.indices 33000 ∧
      final.memory=initial.memory ∧ final.registers=initial.registers ∧
      (∀ i,40000 ≤ i → final.indices i=initial.indices i) := by
  have hpc0 : initial.pc=0 := hpc.trans (entry_label 4 2)
  obtain ⟨tf,f,hRunF,hHaltF,hPcF,hClockF,hRequestF,hDegreeF,hMemF,hRealF,hIndexF⟩:=
    NLARootRequestFloor.floorProgram_correct m bits initial hpc0 hM hBits
  have hRunF' : execute NLARootRequestFloor.floorProgram tf {initial with pc:=0}=some f := by
    have hi : {initial with pc:=0}=initial := by rw [←hpc0]
    rw [hi];exact hRunF
  let a : MachineState:={f with pc:=label 4 2 1}
  have hA : execute fixedProgram (tf+1) initial=some a :=
    placed_kernel_execute 4 2 0 1 tf NLARootRequestFloor.floorProgram
      (by rw [parts_length];decide) (by rfl) initial f hpc hRunF' hHaltF
  let b:=branched a 0 2 (label 4 2 2) (label 4 2 3)
  have hB : execute fixedProgram 2 a=some b := degree_guard 4 2 a rfl
  have hAM : a.indices 0=m := (hIndexF 0 (by decide)).trans hM
  have hBM : b.indices 0=m := by simp [b,branched,hAM]
  have hBPC : b.pc=label 4 2 3 := by simp [b,branched,hAM,show ¬m<2 by omega]
  have hBArena : b.indices 17=arena := by
    have h:=hIndexF 17 (by decide)
    simpa [b,branched,a] using h.trans hArena
  have hRunR:=NLARootStableOutput.reserve_execute {b with pc:=0} rfl
  let r:=NLANaturalIndexCode.run NLARootStableOutput.reserveAssignments {b with pc:=0}
  let c : MachineState:={r with pc:=label 4 2 4}
  have hC : execute fixedProgram 5 b=some c :=
    placed_kernel_execute 4 2 3 4 4 NLARootStableOutput.reserveProgram
      (by rw [parts_length];decide) (by rfl) b r hBPC hRunR.1 hRunR.2
  obtain ⟨hRA,hRM,hRStack,hRPhase,hRMem,hRReal⟩:=
    NLARootStableOutput.reserve_values m arena {b with pc:=0} hBM hBArena
  let final:=branched c 0 201 (label 4 2 5) (label 4 2 6)
  have hD : execute fixedProgram 2 c=some final := size_guard 4 2 c rfl
  have hCPC : c.pc=label 4 2 4 := rfl
  have hCM : c.indices 0=m := hRM
  have hFinalPC : final.pc=label 4 2 (if m ≤ 200 then 5 else 6) := by
    by_cases hs : m ≤ 200
    · simp [final,branched,hCM,hs,show m<201 by omega]
    · simp [final,branched,hCM,hs,show ¬m<201 by omega]
  have hCB : c.indices 4500=effectiveRequest m bits := by
    have hRF : r.indices 4500=b.indices 4500 := by
      apply NLANaturalIndexCode.run_index_outside
      simp [NLARootStableOutput.reserveAssignments,NLANaturalIndexCode.destination]
    have hBF : b.indices 4500=a.indices 4500 := by simp [b,branched]
    exact hRF.trans (hBF.trans hRequestF)
  have hLow (i : ℕ) (hOut : i∉[17,33514,33529,33524,4500,33310,33312,33313]) :
      final.indices i=initial.indices i := by
    have hDB : final.indices i=c.indices i := by
      apply (branched_frames c 0 201 (label 4 2 5) (label 4 2 6)).2.2
      intro h;apply hOut;simp [h]
    have hRC : r.indices i=b.indices i := by
      apply NLANaturalIndexCode.run_index_outside
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hOut
      simp [NLARootStableOutput.reserveAssignments,NLANaturalIndexCode.destination];omega
    have hBI : b.indices i=a.indices i := by
      apply (branched_frames a 0 2 (label 4 2 2) (label 4 2 3)).2.2
      intro h;apply hOut;simp [h]
    exact hDB.trans (hRC.trans (hBI.trans (hIndexF i (by
      intro h;apply hOut
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
      tauto))))
  have hAB : execute fixedProgram (tf+1+2) initial=some b := by
    rw [execute_add,hA,Option.bind_some];exact hB
  have hABC : execute fixedProgram (tf+1+2+5) initial=some c := by
    rw [execute_add,hAB,Option.bind_some];exact hC
  have hAll : execute fixedProgram (tf+1+2+5+2) initial=some final := by
    rw [execute_add,hABC,Option.bind_some];exact hD
  refine ⟨tf+1+2+5+2,final,hAll,by omega,hFinalPC,?_,?_,?_,
    hLow 15 (by decide),hLow 5 (by decide),hLow 33000 (by decide),?_,?_,?_⟩
  · simpa [final,branched] using hRM
  · simpa [final,branched] using hCB
  · simpa [final,branched] using hRA
  · exact hRMem.trans hMemF
  · exact hRReal.trans hRealF
  · intro i hi
    apply hLow i
    simp only [List.mem_cons,List.not_mem_nil,or_false];omega

end NLARootRecursiveEntry
end
