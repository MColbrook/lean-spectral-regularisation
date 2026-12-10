module

public import SpectralRegularisation.Implementation.LargeAnnulusChainProgramWork
public import SpectralRegularisation.Implementation.LargeAnnulusContractionExecutionWork

@[expose] public section

/-! Actual iteration calls inside the finite chain. The endpoint accepts
ordinary polynomial and machine inputs; every call and return is executed.
Program-counter transport reuses the proof architecture of
LargeAnnulusIterationCallerWork. No future trace is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusChainCalls
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLALargeAnnulusIteration NLALargeAnnulusQueryCall NLALargeAnnulusContractionExecution
open scoped BigOperators

def Metadata (m B source arena : ℕ) (s : MachineState) : Prop:=
  s.indices 30000=m ∧ s.indices 30001=source ∧ s.indices 30002=arena ∧
    s.indices 30003=B ∧ s.indices 30024=0 ∧ s.indices 30025=1

theorem metadata_transfer {radix m B source arena : ℕ} {p : ℂ[X]}
    {initial final : MachineState}
    (h : NLALargeAnnulusIteration.Frame radix m B source arena p initial final)
    (hMeta : Metadata m B source arena initial) : Metadata m B source arena final := by
  obtain ⟨hm,hs,ha,hb,hz,ho⟩:=hMeta
  exact ⟨(h.2.2.1 30000 (by omega)).trans hm,
    (h.2.2.1 30001 (by omega)).trans hs,(h.2.2.1 30002 (by omega)).trans ha,
    (h.2.2.1 30003 (by omega)).trans hb,(h.2.2.1 30024 (by omega)).trans hz,
    (h.2.2.1 30025 (by omega)).trans ho⟩

theorem queryFacts_pc_transfer {radix m B source arena : ℕ} {p : ℂ[X]}
    {roots : Fin m→ℂ} {c : ℂ} (inputPC outputPC : ℕ) (initial result : MachineState)
    (h : QueryFacts radix m B source arena p roots c {initial with pc:=inputPC} result) :
    QueryFacts radix m B source arena p roots c initial {result with pc:=outputPC} := by
  exact ⟨h.factor,h.order,h.unit,h.left,h.right,
    NLAAnnulusQuerySetup.Cache.transfer _ _ _ _ _ _ h.cache (fun _ _=>rfl),
    h.centre,h.endpoints,h.lower_monotone,h.upper_monotone,h.target_low,h.target_high,
    h.words,h.memory_frame,h.index_frame,h.real_frame,h.geometric⟩

theorem success_pc_transfer {radix m B source arena : ℕ} {p : ℂ[X]}
    (inputPC outputPC : ℕ) (initial result : MachineState)
    (h : Success radix m B source arena p {initial with pc:=inputPC} result) :
    Success radix m B source arena p initial {result with pc:=outputPC} := by
  obtain ⟨roots,c,hC,hFacts,hTag⟩:=h
  exact ⟨roots,c,hC,queryFacts_pc_transfer inputPC outputPC initial result hFacts,hTag⟩

theorem iteration_call (radix m B source arena : ℕ) (hRadix : 2≤radix) (hm : 200<m)
    (p : ℂ[X]) (c : ℂ) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z : ℂ,p.IsRoot z → ‖z‖≤1) (hC : ‖c‖≤3)
    (hSeparate : source+2*(m+1)≤arena) (initial : MachineState)
    (hpc : initial.pc=NLALargeAnnulusChainProgram.address radix 2)
    (hM : initial.indices 0=m) (hSource : initial.indices 15=source)
    (hArena : initial.indices 17=arena) (hB : initial.indices 197=B)
    (hZero : initial.indices 30024=0)
    (hCentre : (⟨initial.registers 0,initial.registers 1⟩ : ℂ)=c)
    (hWords : ∀ i<m+1,readComplex initial.memory source i=p.coeff i) :
    ∃ ticks final,execute (NLALargeAnnulusChainProgram.chainProgram radix) ticks initial=some final ∧
      ticks≤3*NLALargeAnnulusQueryCall.queryClock radix m B+74 ∧
      NLALargeAnnulusIteration.Frame radix m B source arena p initial final ∧
      ForcedProgress m B p c final ∧ Contractive m p c final ∧
      ((Success radix m B source arena p initial final ∧
        final.pc=NLALargeAnnulusChainProgram.address radix 4) ∨
       (Disk m p c final ∧ final.pc=NLALargeAnnulusChainProgram.address radix 3)) := by
  obtain ⟨ticks,result,hRun,hResult,hContract⟩:=iterationProgram_correct_contractive
    radix m B source arena hRadix hm p c hMonic hDegree hUnit hC hSeparate
    {initial with pc:=0} rfl hM hSource hArena hB hCentre hWords
  obtain ⟨hHalt,hEnd,hClock,hFrame,hForce,hOut⟩:=hResult
  have hCall:=NLALargeAnnulusChainProgram.execute_call radix 2
    (NLALargeAnnulusIterationProgram.iterationProgram radix) (by decide) rfl
    initial result hpc ticks hRun hHalt
  have hZeroResult : result.indices 30024=0:=
    (hFrame.2.2.1 30024 (by omega)).trans hZero
  have hReturn:=NLALargeAnnulusChainProgram.returned_iteration radix result hZeroResult
  refine ⟨ticks+1,NLALargeAnnulusChainProgram.returned radix 2 result,hCall,by omega,
    hFrame,hForce,hContract,?_⟩
  rcases hOut with hSuccess|hDisk
  · have hTag : result.indices 3≠0 := by
      obtain ⟨roots,d,hD,hFacts,hTag⟩:=hSuccess
      exact hTag
    refine Or.inl ⟨?_,by simpa only [if_neg hTag] using hReturn.1⟩
    change Success radix m B source arena p initial
      {result with pc:=NLALargeAnnulusChainProgram.nextAddress radix 2 result}
    exact success_pc_transfer 0 _ initial result hSuccess
  · exact Or.inr ⟨hDisk,by simpa only [if_pos hDisk.1] using hReturn.1⟩

end NLALargeAnnulusChainCalls
end
