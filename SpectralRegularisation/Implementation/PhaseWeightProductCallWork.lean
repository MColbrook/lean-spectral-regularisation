module

public import SpectralRegularisation.Implementation.PhaseWeightArgumentsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseWeightProductCall
open DeterministicSpectralRegularisation NLAPhaseWeightProgram NLAPhaseWeightCode
open NLAPhaseWeightLayout NLAPhaseWeightMetadata

theorem product_call (radix K source A B : ℕ) (hk : 2 ≤ radix)
    (g T : Polynomial ℂ) (hg : g.degree<(padCount K A:WithBot ℕ))
    (hT : T.degree<(padCount K A:WithBot ℕ))
    (s : MachineState) (hp : s.pc=address radix 7) (h : Cache radix K source A B s)
    (h0 : s.indices 0=padCount K A) (h15 : s.indices 15=gPad A B)
    (h16 : s.indices 16=taylorPad K A B) (h17 : s.indices 17=productBase K A B)
    (h18 : s.indices 18=scratchBase K A B)
    (hG : ∀ i : ℕ, i<padCount K A → NLAPolynomialDegree.readComplex s.memory (gPad A B) i=g.coeff i)
    (hTW : ∀ i : ℕ, i<padCount K A → NLAPolynomialDegree.readComplex s.memory (taylorPad K A B) i=T.coeff i) :
    ∃ ticks f,execute (weightProgram radix) ticks s=some f ∧ f.pc=address radix 8 ∧
      ticks≤NLAToomRootExecution.rootClock radix (padCount K A)+1 ∧ Cache radix K source A B f ∧
      (∀ i : ℕ, i<2*padCount K A-1 → NLAPolynomialDegree.readComplex f.memory (productBase K A B) i=(g*T).coeff i) ∧
      (∀ x : ℕ, x<productBase K A B ∨ workspaceEnd radix K A B≤x → f.memory x=s.memory x) ∧
      (∀ i : ℕ, 1024 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 32 ≤ r → f.registers r=s.registers r) := by
  have hLeft : gPad A B+2*padCount K A≤productBase K A B := by unfold productBase taylorPad;omega
  have hRight : taylorPad K A B+2*padCount K A≤productBase K A B := by rfl
  obtain ⟨t,u,he,hh,hpu,hprod,hm,hi,hr,ht⟩:=NLAToomRootExecution.root_execution radix (padCount K A)
    (gPad A B) (taylorPad K A B) (productBase K A B) hk (padCount_positive K A) g T hg hT
    (Or.inl hLeft) (Or.inl hRight) {s with pc:=0} rfl h0 h15 h16 h17
    (by simpa only [scratchBase] using h18) hG hTW
  have hc:=execute_call radix 7 8 (NLAToomRootProgram.rootProgram radix) (by decide) rfl s u hp t he hh
  refine ⟨t+1,callResult radix 8 u,hc,rfl,by omega,?_,hprod,?_,hi,hr⟩
  · exact cache_transfer radix K source A B s _ h (by intro i hi0;exact hi i (by omega))
  · intro x hx
    apply hm x
    simpa only [workspaceEnd,scratchBase,NLAToomRootExecution.scratchWords] using hx

end NLAPhaseWeightProductCall
