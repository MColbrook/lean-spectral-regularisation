module

public import SpectralRegularisation.Implementation.LargeAnnulusOuterProgramWork
public import SpectralRegularisation.Implementation.LargeAnnulusChainInterpretedWork
public import SpectralRegularisation.Implementation.ComplexMedianRootWork

@[expose] public section

/-! Actual phase calls inside the fixed outer controller. These lemmas retain
ordinary input words, charged return instructions and physical output fields;
they do not posit a future median, query trace or candidate-list history. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusOuterCalls
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLALargeAnnulusOuterProgram NLALargeAnnulusOuterPreparation NLANaturalIndexCode
  NLAComplexProjectionMemory

theorem assignment_call (radix b : ℕ) (args : List Assignment) (hb : b < 13)
    (hBlock : block radix b=call radix b (program args))
    (initial : MachineState) (hpc : initial.pc=address radix b) :
    let result:=run args {initial with pc:=0}
    execute (outerProgram radix) (args.length+1) initial=some (returned radix b result) := by
  dsimp only
  obtain ⟨he,hh,_⟩:=program_correct args {initial with pc:=0} rfl
  exact execute_call radix b (program args) hb hBlock initial _ hpc args.length he hh

theorem arena_call (radix K F : ℕ) (initial : MachineState)
    (hpc : initial.pc=address radix 4) (hK : initial.indices 0=K)
    (hF : initial.indices 30012=F) :
    ∃ final,execute (outerProgram radix) 6 initial=some final ∧
      final.pc=address radix 5 ∧ final.indices 0=K ∧
      final.indices 15=initial.indices 15 ∧ final.indices 16=F ∧
      final.indices 30012=F+4*K ∧ final.memory=initial.memory ∧
      final.registers=initial.registers ∧
      (∀ i,i≠16 → i≠30012 → i≠30021 → i≠30022 → final.indices i=initial.indices i) := by
  obtain ⟨result,he,hh,_,h0,h15,h16,hFront,hMem,hReal,hIndex,_⟩:=
    NLAAnnulusFreshMedianArena.arenaProgram_correct K F {initial with pc:=0} rfl hK hF
  have hExec:=execute_call radix 4 NLAAnnulusFreshMedianArena.arenaProgram (by decide)
    rfl initial result hpc 5 he hh
  exact ⟨returned radix 4 result,hExec,returned_linear radix 4 result (by decide) (by decide),
    h0,h15,h16,hFront,hMem,hReal,hIndex⟩

theorem median_call (radix source arena : ℕ) (xs : List ℂ) (hPos : 0 < xs.length)
    (initial : MachineState) (hpc : initial.pc=address radix 6)
    (hN : initial.indices 0=xs.length) (hSource : initial.indices 15=source)
    (hArena : initial.indices 16=arena) (hRead : ReadsComplex initial.memory source xs)
    (hFresh : source+2*xs.length ≤ arena) :
    ∃ ticks final,execute (outerProgram radix) ticks initial=some final ∧
      final.pc=address radix 7 ∧ final.indices 0=xs.length ∧
      final.indices 15=source ∧ final.indices 16=arena ∧
      (⟨final.registers 8,final.registers 9⟩ : ℂ)=NLACoordinateMedian.centre xs ∧
      ReadsComplex final.memory source xs ∧
      (∀ x,x < arena ∨ arena+4*xs.length ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,5111 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,10 ≤ i → final.registers i=initial.registers i) ∧
      ticks ≤ 2*(Nat.clog 2 xs.length*(36*xs.length+7))+12*xs.length+52 := by
  obtain ⟨ticks,result,he,hh,_,h0,h15,h16,hRe,hIm,hWords,hMem,hIndex,hReal,hTime⟩:=
    NLAComplexMedianExecution.medianProgram_correct source arena xs hPos
      {initial with pc:=0} rfl hN hSource hArena hRead hFresh
  have hExec:=execute_call radix 6 NLAComplexMedianProgram.medianProgram (by decide)
    rfl initial result hpc ticks he hh
  refine ⟨ticks+1,returned radix 6 result,hExec,
    returned_linear radix 6 result (by decide) (by decide),h0,h15,h16,?_,hWords,hMem,hIndex,hReal,?_⟩
  · apply Complex.ext
    · exact hRe
    · exact hIm
  · omega

theorem outcome_pc_transfer {radix m B source arena : ℕ} {p : ℂ[X]} {c : ℂ}
    (pc : ℕ) (result : MachineState)
    (h : NLALargeAnnulusChainInterpreted.Outcome radix m B source arena p c result) :
    NLALargeAnnulusChainInterpreted.Outcome radix m B source arena p c {result with pc:=pc} := by
  rcases h with ⟨lastInput,hSuccess⟩|hDisk
  · refine Or.inl ⟨lastInput,?_⟩
    have hSelf : {lastInput with pc:=lastInput.pc}=lastInput := by cases lastInput;rfl
    have hInput : NLALargeAnnulusIteration.Success radix m B source arena p
        {lastInput with pc:=lastInput.pc} result := by
      rw [hSelf]
      exact hSuccess
    exact NLALargeAnnulusChainCalls.success_pc_transfer lastInput.pc pc lastInput result hInput
  · exact Or.inr hDisk

theorem chain_call (radix m B source arena : ℕ) (hRadix : 2 ≤ radix) (hm : 200 < m)
    (p : ℂ[X]) (c : ℂ) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 1) (hC : ‖c‖ ≤ 3)
    (hSeparate : source+2*(m+1) ≤ arena) (initial : MachineState)
    (hpc : initial.pc=address radix 8) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hB : initial.indices 197=B) (hZero : initial.indices 30004=0)
    (hCentre : (⟨initial.registers 0,initial.registers 1⟩ : ℂ)=c)
    (hWords : ∀ i < m+1,readComplex initial.memory source i=p.coeff i) :
    ∃ ticks final,execute (outerProgram radix) ticks initial=some final ∧
      final.pc=(if final.indices 3=0 then address radix 9 else address radix 13) ∧
      ticks ≤ NLALargeAnnulusChainExecution.chainClock radix m B+1 ∧
      NLALargeAnnulusChainExecution.Frame radix m B source arena p initial final ∧
      NLALargeAnnulusChainCalls.Metadata m B source arena final ∧
      NLALargeAnnulusChainInterpreted.Outcome radix m B source arena p c final := by
  obtain ⟨ticks,result,he,ht,hh,_,hFrame,hMeta,hOutcome⟩:=
    NLALargeAnnulusChainInterpreted.chainProgram_geometric radix m B source arena hRadix hm
      p c hMonic hDegree hUnit hC hSeparate {initial with pc:=0} rfl
      hM hSource hArena hB hCentre hWords
  have hExec:=execute_call radix 8 (NLALargeAnnulusChainProgram.chainProgram radix)
    (by decide) rfl initial result hpc ticks he hh
  have hResultZero : result.indices 30004=0 :=
    (hFrame.2.2.1 30004 (by decide) (by decide)).trans hZero
  refine ⟨ticks+1,returned radix 8 result,hExec,returned_chain radix result hResultZero,
    Nat.add_le_add_right ht 1,hFrame,hMeta,?_⟩
  exact outcome_pc_transfer (nextAddress radix 8 result) result hOutcome

end NLALargeAnnulusOuterCalls
end
