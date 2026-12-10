module

/- Attributed source port of ToomPolynomialRowMachineWork; original pinned source SHA256 cee006173dd5c2ab6c282ac793be4677f0515d48a5a14ec9b91e7034aade6437. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.PolynomialRowProductMachineWork
public import SpectralRegularisation.Implementation.QuotientProductClientBackendWork

@[expose] public section

/-! An ordinary-input polynomial row program with the actual Toom backend
and an internally computed linear workspace stride. -/

noncomputable section

namespace NLAFFTClientPolynomialRowMachine

open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
  NLAPolynomialRowProductMachine

def prefixCode (k : ℕ) : Program := [
  .indexLiteral 1113 (4+67*k) 1,.indexMul 1106 1113 1100 2]

def concreteRowProgram (k : ℕ) : Program :=
  embedProgram (prefixCode k) (rowProgram (NLAQuotientProductClientBackend.rootProgram k)) [] .halt

def prefixState (k : ℕ) (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 1113 (4+67*k)
  {s with pc := 2,indices := Function.update ix 1106 ((4+67*k)*s.indices 1100)}

theorem scratchWords_formula (k P : ℕ) : NLAQuotientProductClientBackend.scratchWords k P = 67*k*P := by rfl

theorem concreteRowProgram_length (k : ℕ) :
    (concreteRowProgram k).length = 54+2*(NLAQuotientProductClientBackend.rootProgram k).length := by
  simp [concreteRowProgram,embedProgram,prefixCode,rowProgram_length]
  omega

theorem prefix_execute (k : ℕ) (s : MachineState) (hpc : s.pc = 0) :
    execute (concreteRowProgram k) 2 s = some (prefixState k s) := by
  simp [execute,step,concreteRowProgram,embedProgram,prefixCode,prefixState,hpc]

theorem concreteRowProgram_correct (k : ℕ) (hk : 32 ≤ k)
    (P asrc bsrc fsrc gsrc out : ℕ) (hP : 0 < P)
    (hA : asrc+2*P ≤ out) (hB : bsrc+2*P ≤ out)
    (hF : fsrc+2*P ≤ out) (hG : gsrc+2*P ≤ out)
    (a b f g : Polynomial ℂ)
    (ha : a.degree < (P : WithBot ℕ)) (hb : b.degree < (P : WithBot ℕ))
    (hf : f.degree < (P : WithBot ℕ)) (hg : g.degree < (P : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = 0)
    (hCount : initial.indices 1100 = P) (hASrc : initial.indices 1101 = asrc)
    (hBSrc : initial.indices 1102 = bsrc) (hFSrc : initial.indices 1103 = fsrc)
    (hGSrc : initial.indices 1104 = gsrc) (hOut : initial.indices 1105 = out)
    (hAWords : ∀ i < P, readComplex initial.memory asrc i = a.coeff i)
    (hBWords : ∀ i < P, readComplex initial.memory bsrc i = b.coeff i)
    (hFWords : ∀ i < P, readComplex initial.memory fsrc i = f.coeff i)
    (hGWords : ∀ i < P, readComplex initial.memory gsrc i = g.coeff i) :
    let stride := (4+67*k)*P
    ∃ steps final, execute (concreteRowProgram k) steps initial = some final ∧
      Halted (concreteRowProgram k) final ∧ final.pc = 53+2*(NLAQuotientProductClientBackend.rootProgram k).length ∧
      final.indices 1106 = stride ∧
      (∀ i < 2*P-1, readComplex final.memory out i = (a*f+b*g).coeff i) ∧
      (∀ address, address < out ∨ out+2*stride ≤ address → final.memory address = initial.memory address) ∧
      (∀ i, 1024 ≤ i → i ≠ 1106 → i ≠ 1110 → i ≠ 1111 → i ≠ 1112 → i ≠ 1113 →
        final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ 2*NLAQuotientProductClientBackend.rootClock k P+22*(2*P-1)+34 := by
  let stride := (4+67*k)*P
  have hStride : 4*P+NLAQuotientProductClientBackend.scratchWords k P ≤ stride := by
    rw [scratchWords_formula]
    dsimp [stride]
    exact le_of_eq (by ring)
  have hSetup := prefix_execute k initial hpc
  obtain ⟨ticks,final,hRun,hStop,hPc,hWords,hMem,hIx,hReal,hCost⟩ :=
    rowProgram_in_caller (prefixCode k) [] .halt (NLAQuotientProductClientBackend.rootProgram k)
      (NLAQuotientProductClientBackend.scratchWords k) (NLAQuotientProductClientBackend.rootClock k)
      (NLAQuotientProductClientBackend.productBackend k hk) P asrc bsrc fsrc gsrc out stride hP hStride
      hA hB hF hG a b f g ha hb hf hg (prefixState k initial)
      (by simp [prefixState,prefixCode])
      (by simp [prefixState,hCount]) (by simp [prefixState,hASrc])
      (by simp [prefixState,hBSrc]) (by simp [prefixState,hFSrc])
      (by simp [prefixState,hGSrc]) (by simp [prefixState,hOut])
      (by simp [prefixState,hCount,stride]) hAWords hBWords hFWords hGWords
  change execute (concreteRowProgram k) ticks (prefixState k initial) = some final at hRun
  change Halted (concreteRowProgram k) final at hStop
  have hAll := NLAScalarTrialSelector.execute_trans _ 2 ticks initial _ final hSetup hRun
  refine ⟨2+ticks,final,hAll,hStop,?_,?_,hWords,hMem,?_,hReal,by omega⟩
  · simp only [prefixCode,List.length_cons,List.length_nil] at hPc
    omega
  · simpa [prefixState,hCount,stride] using hIx 1106 (by decide) (by decide) (by decide) (by decide)
  · intro i hi hi1106 hi1110 hi1111 hi1112 hi1113
    rw [hIx i hi hi1110 hi1111 hi1112]
    simp [prefixState,Function.update_of_ne hi1106,Function.update_of_ne hi1113]

theorem concreteRowProgram_in_caller (before after : Program) (stop : Instruction) (k : ℕ) (hk : 32 ≤ k)
    (P asrc bsrc fsrc gsrc out : ℕ) (hP : 0 < P)
    (hA : asrc+2*P ≤ out) (hB : bsrc+2*P ≤ out)
    (hF : fsrc+2*P ≤ out) (hG : gsrc+2*P ≤ out)
    (a b f g : Polynomial ℂ)
    (ha : a.degree < (P : WithBot ℕ)) (hb : b.degree < (P : WithBot ℕ))
    (hf : f.degree < (P : WithBot ℕ)) (hg : g.degree < (P : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hCount : initial.indices 1100 = P) (hASrc : initial.indices 1101 = asrc)
    (hBSrc : initial.indices 1102 = bsrc) (hFSrc : initial.indices 1103 = fsrc)
    (hGSrc : initial.indices 1104 = gsrc) (hOut : initial.indices 1105 = out)
    (hAWords : ∀ i < P, readComplex initial.memory asrc i = a.coeff i)
    (hBWords : ∀ i < P, readComplex initial.memory bsrc i = b.coeff i)
    (hFWords : ∀ i < P, readComplex initial.memory fsrc i = f.coeff i)
    (hGWords : ∀ i < P, readComplex initial.memory gsrc i = g.coeff i) :
    let stride := (4+67*k)*P
    ∃ steps final, execute (embedProgram before (concreteRowProgram k) after stop) steps initial = some final ∧
      (embedProgram before (concreteRowProgram k) after stop)[final.pc]? = some stop ∧ final.pc = before.length+(53+2*(NLAQuotientProductClientBackend.rootProgram k).length) ∧
      final.indices 1106 = stride ∧
      (∀ i < 2*P-1, readComplex final.memory out i = (a*f+b*g).coeff i) ∧
      (∀ address, address < out ∨ out+2*stride ≤ address → final.memory address = initial.memory address) ∧
      (∀ i, 1024 ≤ i → i ≠ 1106 → i ≠ 1110 → i ≠ 1111 → i ≠ 1112 → i ≠ 1113 →
        final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ 2*NLAQuotientProductClientBackend.rootClock k P+22*(2*P-1)+34 := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hStrideOut,hWords,hMem,hIx,hReal,hCost⟩ :=
    concreteRowProgram_correct k hk P asrc bsrc fsrc gsrc out hP hA hB hF hG
      a b f g ha hb hf hg {initial with pc := 0} rfl hCount hASrc hBSrc hFSrc hGSrc hOut
      hAWords hBWords hFWords hGWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before (concreteRowProgram k) after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before (concreteRowProgram k) after stop final hHalt,
    congrArg (before.length+·) hPc,hStrideOut,hWords,hMem,hIx,hReal,hCost⟩
end NLAFFTClientPolynomialRowMachine

end
