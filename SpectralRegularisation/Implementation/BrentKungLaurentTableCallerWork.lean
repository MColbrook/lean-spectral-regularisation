module

public import SpectralRegularisation.Implementation.BrentKungLaurentTableExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentTableCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
  NLABrentKungLaurentTableProgram NLABrentKungLaurentTableData NLABrentKungLaurentTableExecution

theorem rowTableProgram_length (radix : ℕ) : (rowTableProgram radix).length=address radix 6+1 := by
  rw [root_split radix 6 (by decide)]
  have hAfter : afterBlocks radix 6=[] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length radix 6 (by decide)]
  rfl

theorem rowTableProgram_in_caller (before after : Program) (stop : Instruction)
    (radix e rows source mbase output B : ℕ) (hk : 2≤radix) (he : 0<e)
    (hSource : source+tableWords e rows≤B) (hModulus : mbase+2*(e+1)≤B)
    (hOutput : output+tableWords e rows≤B)
    (hSourceSep : source+tableWords e rows≤output ∨ output+tableWords e rows≤source)
    (hModulusSep : mbase+2*(e+1)≤output ∨ output+tableWords e rows≤mbase)
    (q : ℕ → Polynomial ℂ) (M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (hq : ∀ r<rows,(q r).degree<(e : WithBot ℕ)) (s : MachineState) (hpc : s.pc=before.length)
    (hInput : Inputs e rows source mbase output B s)
    (hQWords : ∀ r<rows,∀ i<e,readComplex s.memory (rowBase e source r) i=(q r).coeff i)
    (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (embedProgram before (rowTableProgram radix) after stop) ticks s=some final ∧
      (embedProgram before (rowTableProgram radix) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address radix 6 ∧ ticks≤tableClock radix e rows ∧
      final.indices 0=e ∧ final.indices 1=rows ∧ final.indices 16=output ∧
      final.indices 17=NLABrentKungRawLaurentRowArena.arenaEnd radix e B ∧
      (∀ r<rows,∀ i<e,readComplex final.memory (rowBase e output r) i=(rowPolynomial e (q r) M).coeff i) ∧
      (∀ r<rows,∀ i<e,readComplex final.memory (rowBase e source r) i=(q r).coeff i) ∧
      (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
      (∀ x,(x<output ∨ output+tableWords e rows≤x) →
        (x<B ∨ NLABrentKungRawLaurentRowArena.arenaEnd radix e B≤x) → final.memory x=s.memory x) ∧
      (∀ r,3160≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  let start : MachineState := {s with pc := 0}
  have hStartInput : Inputs e rows source mbase output B start :=
    ⟨hInput.degree,hInput.rowCount,hInput.sourceBase,hInput.modulus,hInput.outputBase,hInput.workspace⟩
  obtain ⟨ticks,result,hRun,hHalt,hPc,hClock,hCount,hRows,hBase,hEnd,hWords,hSources,hModulusWords,hMemory,hIndices,hRegisters⟩ :=
    rowTableProgram_correct radix e rows source mbase output B hk he hSource hModulus hOutput hSourceSep
      hModulusSep q M hM hDegree hq start rfl hStartInput hQWords hMWords
  have hStart : relocateState before.length start=s := by
    change {s with pc := before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hCall := embedProgram_execute before (rowTableProgram radix) after stop ticks start result hRun
  rw [hStart] at hCall
  exact ⟨ticks,relocateState before.length result,hCall,
    embedProgram_halt_target before (rowTableProgram radix) after stop result hHalt,
    congrArg (before.length+·) hPc,hClock,hCount,hRows,hBase,hEnd,hWords,hSources,hModulusWords,hMemory,hIndices,hRegisters⟩

end NLABrentKungLaurentTableCaller
