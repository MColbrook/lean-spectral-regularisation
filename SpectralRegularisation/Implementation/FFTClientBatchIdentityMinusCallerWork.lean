module

/- Attributed higher-client port of BatchIdentityMinusCallerWork; original guarded source
SHA256 9ee0e3e85306e0dc7109d0fbe81418bad8783bf6dcc5ae0eeb6b46a049dabd30. Actual polynomial
execution is retargeted to the proved quotient-FFT backend and fixed radix32 layout; all
runtime dimensions, input norms, source bounds and output/frame meanings are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientBatchIdentityMinusRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientBatchIdentityMinusCaller
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLAFFTClientBatchIdentityMinusProgram NLAFFTClientBatchIdentityMinusCalls NLAFFTClientBatchIdentityMinusData
open NLAFFTClientBatchIdentityMinusMetadata NLAFFTClientBatchIdentityMinusInvariant NLAFFTClientBatchIdentityMinusRows

open NLAFFTClientBatchIdentityMinusRoot

theorem batchProgram_in_caller (before after : Program) (stop : Instruction) (N k T A : ℕ) (s : MachineState) (hp : s.pc=before.length)
    (hN : s.indices 47800=N) (hk : s.indices 47801=k)
    (hT : s.indices 47802=T) (hA : s.indices 47803=A)
    (hSep : T+2*(N+1)*k*k≤A) :
    ∃ticks final, execute (embedProgram before batchProgram after stop) ticks s=some final ∧
      ticks≤clock N k ∧ (embedProgram before batchProgram after stop)[final.pc]?=some stop ∧ final.pc=before.length+address 11 ∧
      final.indices 0=N ∧ final.indices 1=k ∧ final.indices 15=T ∧
      final.indices 16=A ∧ final.indices 17=A+2*N ∧ final.indices 18=A+2*N ∧
      (∀r, r < k → ∀c, c < k → ∀j, j < N →
        readComplex final.memory T (NLAReferenceCauchyPencilEntry.matrixEntryIndex k r c j)=
          (if r=c then 1 else 0)-
            readComplex s.memory T (NLAReferenceCauchyPencilEntry.matrixEntryIndex k r c j)) ∧
      (∀x,(x < T ∨ T+2*N*k*k≤x) ∧ (x < A ∨ A+2*N≤x) →
        final.memory x=s.memory x) ∧
      (∀i,47900≤ i → final.indices i=s.indices i) ∧
      (∀i,32≤ i → final.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨ticks,final,he,hb,hh,hpc,h0,h1,h15,h16,h17,h18,hw,hm,hi,hr⟩:=
    batchProgram_correct N k T A initial rfl hN hk hT hA hSep
  have hs : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have ht:=embedProgram_execute before batchProgram after stop ticks initial final he
  rw [hs] at ht
  exact ⟨ticks,relocateState before.length final,ht,hb,
    embedProgram_halt_target before batchProgram after stop final hh,
    congrArg (before.length+·) hpc,h0,h1,h15,h16,h17,h18,hw,hm,hi,hr⟩

theorem clock_real_bound (N k : ℕ) :
    (clock N k:ℝ)≤100*((N:ℝ)+1)*((k:ℝ)+1)^2 := by
  exact_mod_cast clock_bound N k

end NLAFFTClientBatchIdentityMinusCaller
