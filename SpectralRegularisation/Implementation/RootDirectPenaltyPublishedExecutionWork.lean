module

public import SpectralRegularisation.Implementation.RootDirectPenaltyPublishedDataWork

@[expose] public section

/-! Actual charged publication of the exact direct coefficient. Frozen
Direct62 is executed and reused with attribution, without new proof credit.
Only two low REAL copies and the two compiler transfers are added. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDirectPenaltyPublished
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler

def publisherFinal (s : MachineState) : MachineState :=
  {s with pc:=2,registers:=Function.update (Function.update s.registers
    20 (s.registers 118190)) 21 (s.registers 118191)}

theorem publisher_correct (initial : MachineState) (hp : initial.pc=0) :
    ∃ final : MachineState,execute publisherProgram 2 initial=some final ∧
      Halted publisherProgram final ∧ final.pc=2 ∧
      NLAExponentialWeightCoefficientProgram.coefficientInput final=
        NLARootDirectPenaltyCoefficient.output initial ∧
      final.memory=initial.memory ∧ final.indices=initial.indices ∧
      (∀ i : ℕ,i≠20 → i≠21 → final.registers i=initial.registers i) := by
  refine ⟨publisherFinal initial,?_,rfl,rfl,?_,rfl,rfl,?_⟩
  · simp [execute,step,publisherProgram,hp,publisherFinal]
  · rfl
  · intro i h20 h21
    simp [publisherFinal,h20,h21]

theorem program_clock (n : ℕ) : NLARootDirectPenaltyCoefficient.ticks n+4 ≤ 80*(n+1)^2 := by
  dsimp only [NLARootDirectPenaltyCoefficient.ticks]
  nlinarith only [Nat.zero_le n,Nat.zero_le (n*n)]

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted program s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,program,hp,size] using h

theorem program_correct (initial : MachineState) (hp : initial.pc=0)
    (hd : 0 < initial.registers 90000)
    (hE : initial.indices 118000+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hu : initial.indices 118001+2*initial.indices 0 ≤ initial.indices 31)
    (hv : initial.indices 118002+2*initial.indices 0 ≤ initial.indices 31) :
    ∃ final : MachineState,
      execute program (NLARootDirectPenaltyCoefficient.ticks (initial.indices 0)+4) initial=some final ∧
      Halted program final ∧ Result initial final := by
  obtain ⟨middle,heRaw,hhRaw,hpcRaw,hRaw⟩:=
    NLARootDirectPenaltyCoefficient.program_correct initial hp hd hE hu hv
  obtain ⟨out,hePub,hhPub,hpcPub,hValuePub,hmPub,hiPub,hrPub⟩:=
    publisher_correct {middle with pc:=0} rfl
  have hStart : {initial with pc:=0}=initial := by
    cases initial
    cases hp
    rfl
  have heRaw0 : execute NLARootDirectPenaltyCoefficient.coefficientProgram
      (NLARootDirectPenaltyCoefficient.ticks (initial.indices 0)) {initial with pc:=0}=some middle := by
    rw [hStart]
    exact heRaw
  let total:=NLARootDirectPenaltyCoefficient.ticks (initial.indices 0)+1+(2+1+0)
  have hTrace : ChainExecution sources initial total out :=
    .cons _ _ initial middle out (NLARootDirectPenaltyCoefficient.ticks (initial.indices 0))
      (2+1+0) heRaw0 hhRaw (.cons _ [] middle out out 2 0 hePub hhPub (.nil out))
  have he:=NLARootChargedChainEndpoint.chain_executes sources size
    (by simp [sources]) initial out total hp hTrace
  let final:MachineState:={out with pc:=size}
  have hTotal : NLARootDirectPenaltyCoefficient.ticks (initial.indices 0)+4=total := rfl
  have hHigh : NLARootDirectPenaltyCoefficient.output out=
      NLARootDirectPenaltyCoefficient.output middle := by
    apply Complex.ext
    · exact hrPub 118190 (by decide) (by decide)
    · exact hrPub 118191 (by decide) (by decide)
  refine ⟨final,?_,program_halted final rfl,?_,?_,?_,?_,?_,?_⟩
  · rw [hTotal]
    exact he
  · exact hValuePub.trans hRaw.value
  · exact hHigh.trans hRaw.value
  · exact hmPub.trans hRaw.memory
  · intro i hi
    exact (congrFun hiPub i).trans (hRaw.indices i hi)
  · intro i hi h20 h21
    exact (hrPub i h20 h21).trans (hRaw.registers i hi)
  · exact ⟨middle,hRaw,hmPub,hiPub,hrPub⟩

theorem exists_fixed_published_direct_coefficient :
    ∃ (code : Program) (C : ℕ),code=program ∧ C=80 ∧ 0<C ∧
      ∀ initial : MachineState,initial.pc=0 → 0 < initial.registers 90000 →
        initial.indices 118000+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31 →
        initial.indices 118001+2*initial.indices 0 ≤ initial.indices 31 →
        initial.indices 118002+2*initial.indices 0 ≤ initial.indices 31 →
        ∃ ticks final,execute code ticks initial=some final ∧ Halted code final ∧
          ticks ≤ C*(initial.indices 0+1)^2 ∧ Result initial final := by
  refine ⟨program,80,rfl,rfl,by decide,?_⟩
  intro initial hp hd hE hu hv
  obtain ⟨final,he,hh,hResult⟩:=program_correct initial hp hd hE hu hv
  exact ⟨NLARootDirectPenaltyCoefficient.ticks (initial.indices 0)+4,final,he,hh,program_clock _,hResult⟩

theorem result_paper_coefficient {initial final : MachineState} (h : Result initial final)
    (p : NLARootLocalStagePotential.Parameters)
    (hn : initial.indices 0=p.n) (hL : initial.indices 91010=p.L)
    (hd : initial.registers 90000=p.delta) (hr : initial.registers 106180=p.radius) :
    NLAExponentialWeightCoefficientProgram.coefficientInput final=
      NLARootLocalStagePotential.coefficient p
        (NLAMatrixMemoryRefinement.readMatrix initial.memory (initial.indices 118000) p.n)
        (NLARootLocalStagePotential.rowOuter
          (fun i : Fin p.n=>NLAPolynomialDegree.readComplex initial.memory (initial.indices 118001) i.val)
          (fun j : Fin p.n=>NLAPolynomialDegree.readComplex initial.memory (initial.indices 118002) j.val)) := by
  obtain ⟨middle,hRaw,hm,hi,hReal⟩:=h.raw_witness
  exact h.value.trans (hRaw.value.symm.trans
    (NLARootDirectPenaltyCoefficient.result_paper_coefficient hRaw p hn hL hd hr))

end NLARootDirectPenaltyPublished
end
