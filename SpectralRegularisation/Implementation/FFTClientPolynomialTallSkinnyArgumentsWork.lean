module

/- Attributed source port of PolynomialTallSkinnyArgumentsWork; original pinned source SHA256 67c49fae99068c53d2426389e8673383f7659e1b09f987c48607c421066b9c25. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyControlWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialTallSkinnyArguments
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialTallSkinnyProgram NLAFFTClientPolynomialTallSkinnyData NLAFFTClientPolynomialTallSkinnyControl
variable {q R : ℕ}

theorem arguments_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (outer inner : ℕ) (args : List Assignment) (b next : ℕ) (hb : b < 24)
    (hBlock : block K scheme b=call K scheme b next (program args))
    (hLow : ∀ a∈args, destination a < 15000)
    (s : MachineState) (hpc : s.pc=address K scheme b)
    (hc : Counted L s) (hp : Pointers L outer inner s) :
    ∃ t, execute (tallSkinnyProgram K scheme) (args.length+1) s=some t ∧
      t.pc=address K scheme next ∧ Counted L t ∧ Pointers L outer inner t ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      t.indices=(run args {s with pc:=0}).indices ∧
      (∀ i, 15000 ≤ i → t.indices i=s.indices i) := by
  have hKeeps : ∀ a∈args, ¬paramSlot (destination a) := by
    intro a ha hh
    have h:=hLow a ha
    dsimp only [paramSlot] at hh
    omega
  have hWrites : ∀ a∈args, destination a < 15200 := by
    intro a ha
    have h:=hLow a ha
    omega
  obtain ⟨t,he,hpt,hct,hm,hr,hidx,hHigh⟩:=settings_execute K scheme L args b next hb
    hBlock hKeeps hWrites s hpc hc.params
  have hArgsHigh (i : ℕ) (hi : 15000 ≤ i) : t.indices i=s.indices i := by
    rw [hidx]
    apply run_index_outside
    intro a ha
    have h:=hLow a ha
    omega
  exact ⟨t,he,hpt,counted_transfer L s t hc hArgsHigh,
    pointers_transfer L outer inner s t hp (fun i hi => hArgsHigh i (by omega)),hm,hr,hidx,hArgsHigh⟩

end NLAFFTClientPolynomialTallSkinnyArguments
