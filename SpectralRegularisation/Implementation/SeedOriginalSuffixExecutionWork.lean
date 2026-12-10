module

public import SpectralRegularisation.Implementation.SeedOriginalSuffixStateWork

@[expose] public section

/-! One fixed actual suffix constructs every stage result internally, then
uses the reviewed compiler to execute all charged transfers. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedOriginalSuffix
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLAComplexSelectionMemory
  NLASeedOriginalSuffixProgram

theorem suffixProgram_correct (q R : ℕ) (kernel : Program) (C : ℝ) (hq : 2 ≤ q) (hC : 0 ≤ C)
    (hBackend : NLAExternalUniformInverseBackend.StandaloneSpec kernel q R 3 C)
    (initial : MachineState) (hp : initial.pc=0) (hn : 2 ≤ initial.indices 0)
    (hT : initial.indices 91080+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hV : initial.indices 91081+2*initial.indices 0 ≤ initial.indices 31)
    (hR : initial.indices 18+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hL : initial.indices 17+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hU : initial.indices 91063+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hW : initial.indices 91064+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hDiv : ∀ i j : Fin (initial.indices 0),i < j →
      word initial.memory (initial.indices 91081) j.val-
        word initial.memory (initial.indices 91080) (i.val*initial.indices 0+i.val)≠0) :
    ∃ ticks final,execute (suffixProgram q R kernel) ticks initial=some final ∧
      Halted (suffixProgram q R kernel) final ∧ final.pc=size q R kernel ∧
      (ticks:ℝ) ≤ (C+900)*((initial.indices 0:ℝ)+1)^3 ∧ Result q R initial final := by
  obtain ⟨a,b,s,inv,hPair,hClockS,hClockI,hS,hI⟩:=
    NLASeedOriginalSuffixPair.pair_execution q R kernel C hq hC hBackend initial hn hT hV hDiv
  have hRInv:=NLASeedOriginalSuffixPair.source_span hS hI 18
    (NLASeedOriginalSuffixPair.metadata hS hI 18 (by decide) (by decide) (by decide)) hR
  have hLInv:=NLASeedOriginalSuffixPair.source_span hS hI 17
    (NLASeedOriginalSuffixPair.metadata hS hI 17 (by decide) (by decide) (by decide)) hL
  have hUInv:=NLASeedOriginalSuffixPair.source_span hS hI 91063
    (NLASeedOriginalSuffixPair.high_indices hS hI 91063 (by decide) (Or.inl (by decide)) (by decide) (by decide)) hU
  have hWInv:=NLASeedOriginalSuffixPair.source_span hS hI 91064
    (NLASeedOriginalSuffixPair.high_indices hS hI 91064 (by decide) (Or.inl (by decide)) (by decide) (by decide)) hW
  have hTInv:=NLASeedOriginalSuffixPair.source_span hS hI 91080
    (NLASeedOriginalSuffixPair.high_indices hS hI 91080 (by decide) (Or.inl (by decide)) (by decide) (by decide)) hT
  have hSInv:=NLASeedOriginalSuffixPair.basis_span hS hI
  have hVInv:=hI.inverse_span
  obtain ⟨c,raw,heP,hhP,hpcP,hClockP,hPRaw⟩:=
    NLARootSeedOriginalProductsExecution.originalProductsProgram_correct {inv with pc:=0} rfl
      hRInv hLInv hUInv hWInv hTInv hSInv hVInv
  have hP : NLARootSeedOriginalProductsExecution.Result inv raw := hPRaw.pc_transfer inv.pc raw.pc
  have hTail : ChainExecution [NLARootSeedOriginalProductsProgram.originalProductsProgram] inv (c+1+0) raw :=
    ChainExecution.cons _ [] inv raw raw c 0 heP hhP (ChainExecution.nil raw)
  have hAll : ChainExecution (sources q R kernel) initial (a+1+(b+1+0)+(c+1+0)) raw := by
    exact NLARootSeedTriangularJoin.chain_append hPair _ raw _ hTail
  have he:=chain_executes q R kernel hAll hp
  have hResult : Result q R initial {raw with pc:=size q R kernel} :=
    ⟨⟨s,inv,hS,hI,hP.pc_transfer inv.pc (size q R kernel)⟩⟩
  refine ⟨a+1+(b+1+0)+(c+1+0),{raw with pc:=size q R kernel},he,
    program_halted q R kernel _ rfl,rfl,?_,hResult⟩
  have hnInv:=NLASeedOriginalSuffixPair.dimension hS hI
  have hc : c ≤ 500*(initial.indices 0+1)^3 := by simpa only [hnInv] using hClockP
  have hClock:=summed_clock (initial.indices 0) a b c C hClockS hClockI hc
  simpa only [show a+1+(b+1+0)+(c+1+0)=a+1+(b+1+(c+1+0)) by omega] using hClock

theorem suffixProgram_in_caller (q R : ℕ) (kernel : Program) (C : ℝ) (hq : 2 ≤ q) (hC : 0 ≤ C)
    (hBackend : NLAExternalUniformInverseBackend.StandaloneSpec kernel q R 3 C)
    (before after : Program) (stop : Instruction) (initial : MachineState) (hp : initial.pc=before.length)
    (hn : 2 ≤ initial.indices 0)
    (hT : initial.indices 91080+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hV : initial.indices 91081+2*initial.indices 0 ≤ initial.indices 31)
    (hR : initial.indices 18+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hL : initial.indices 17+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hU : initial.indices 91063+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hW : initial.indices 91064+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hDiv : ∀ i j : Fin (initial.indices 0),i < j →
      word initial.memory (initial.indices 91081) j.val-
        word initial.memory (initial.indices 91080) (i.val*initial.indices 0+i.val)≠0) :
    ∃ ticks final,execute (embedProgram before (suffixProgram q R kernel) after stop) ticks initial=some final ∧
      (embedProgram before (suffixProgram q R kernel) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+size q R kernel ∧
      (ticks:ℝ) ≤ (C+900)*((initial.indices 0:ℝ)+1)^3 ∧ Result q R initial final := by
  obtain ⟨ticks,result,he,hh,hpc,hclock,hfinal⟩:=
    suffixProgram_correct q R kernel C hq hC hBackend {initial with pc:=0} rfl hn hT hV hR hL hU hW hDiv
  have hstart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hp]
  have hembed:=embedProgram_execute before (suffixProgram q R kernel) after stop ticks {initial with pc:=0} result he
  rw [hstart] at hembed
  exact ⟨ticks,relocateState before.length result,hembed,
    embedProgram_halt_target before _ after stop result hh,congrArg (before.length+·) hpc,hclock,
    hfinal.pc_transfer initial.pc (before.length+result.pc)⟩

end NLASeedOriginalSuffix
end
