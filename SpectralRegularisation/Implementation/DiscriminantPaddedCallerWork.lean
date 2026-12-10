module

public import SpectralRegularisation.Implementation.DiscriminantPaddedRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLADiscriminantPaddedRoot
open DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend NLAPolynomialDegree
open NLADiscriminantPhaseLayout NLADiscriminantPadProgram

theorem paddedDiscriminantProgram_in_caller (before after : Program) (stop : Instruction) (backend : UniformBackend) (n ps qs B : ℕ)
    (p q : Polynomial ℂ) (hMonic : p.Monic) (hSep : p.Separable) (hDegree : p.natDegree=n)
    (hStrict : q.natDegree<n) (s : MachineState) (hp : s.pc=before.length)
    (hInput : NLABrentKungDiscriminantSetup.Inputs n ps qs B s) (hn : s.indices 40500=n)
    (hPBefore : ps+2*(n+1) ≤ B) (hQBefore : qs+2*(n+1) ≤ B)
    (hPWords : ∀ i<n+1,readComplex s.memory ps i=p.coeff i)
    (hQWords : ∀ i<n+1,readComplex s.memory qs i=q.coeff i) :
    ∃ (g : Polynomial ℂ) (scale : ℂ) (ticks : ℕ) (f : MachineState),scale≠0 ∧ (∀ t,(p-Polynomial.C t*q).discr=scale*g.eval t) ∧
      execute (embedProgram before (paddedDiscriminantProgram backend) after stop) ticks s=some f ∧ (embedProgram before (paddedDiscriminantProgram backend) after stop)[f.pc]?=some stop ∧
      f.pc=before.length+((actualLayout backend).size+57) ∧ f.indices 0=2*n+1 ∧
      0<f.indices 0 ∧ f.indices 0 ≤ 4*n+3 ∧
      B ≤ f.indices 16 ∧ f.indices 16+2*f.indices 0=f.indices 17 ∧
      g.degree<(f.indices 0:WithBot ℕ) ∧
      (∀ i<f.indices 0,readComplex f.memory (f.indices 16) i=g.coeff i) ∧
      g.eval 0≠0 ∧ g.natDegree ≤ 2*n-2 ∧
      (∀ x : ℕ,x<B ∨ f.indices 17 ≤ x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,34600 ≤ i → f.indices i=s.indices i) ∧ (∀ i : ℕ,70 ≤ i → f.registers i=s.registers i) ∧
      (ticks:ℝ) ≤ NLABrentKungDiscriminantRuntime.clockConstant backend*
        NLABrentKungGeneralRuntime.majorant backend (NLABrentKungDiscriminantRuntime.rateSize n)+38*n+63  := by
  let initial : MachineState:={s with pc:=0}
  have hInput0 : NLABrentKungDiscriminantSetup.Inputs n ps qs B initial :=
    ⟨hInput.degreeValue,hInput.pSource,hInput.qSource,hInput.arena⟩
  obtain ⟨g,scale,t,f,hScale,hIdentity,he,hh,hpf,rest⟩:=
    paddedDiscriminantProgram_correct backend n ps qs B p q hMonic hSep hDegree hStrict initial rfl
      hInput0 hn hPBefore hQBefore hPWords hQWords
  have hstart : relocateState before.length initial=s := by
    cases s;simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨g,scale,t,relocateState before.length f,hScale,hIdentity,?_,?_,?_,rest⟩
  · simpa only [hstart] using embedProgram_execute before (paddedDiscriminantProgram backend) after stop t initial f he
  · exact embedProgram_halt_target before (paddedDiscriminantProgram backend) after stop f hh
  · simp only [relocateState,hpf]

end NLADiscriminantPaddedRoot
