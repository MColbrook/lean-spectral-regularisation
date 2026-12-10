module

public import SpectralRegularisation.Implementation.PhaseWeightProductCallWork
public import SpectralRegularisation.Implementation.PhaseWeightReturnWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseWeightSuffix
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPhaseWeightProgram NLAPhaseWeightCode
open NLAPhaseWeightLayout NLAPhaseWeightMetadata NLAPhaseWeightPadCalls NLAPhaseWeightArguments
open NLAPhaseWeightProductCall NLAPhaseWeightReturn

theorem product_suffix (radix K source A B : ℕ) (hk : 2 ≤ radix)
    (g T : Polynomial ℂ) (hg : g.degree<(padCount K A:WithBot ℕ))
    (hT : T.degree<(padCount K A:WithBot ℕ))
    (s : MachineState) (hp : s.pc=address radix 6) (h : Cache radix K source A B s)
    (hG : ∀ i : ℕ, i<padCount K A → NLAPolynomialDegree.readComplex s.memory (gPad A B) i=g.coeff i)
    (hTW : ∀ i : ℕ, i<padCount K A → NLAPolynomialDegree.readComplex s.memory (taylorPad K A B) i=T.coeff i) :
    ∃ ticks f,execute (weightProgram radix) ticks s=some f ∧ Halted (weightProgram radix) f ∧
      f.pc=address radix 8+4 ∧ ticks≤NLAToomRootExecution.rootClock radix (padCount K A)+11 ∧
      f.indices 0=outputCount K A ∧ f.indices 15=productBase K A B ∧
      f.indices 17=workspaceEnd radix K A B ∧ f.indices 19=A ∧
      (∀ i : ℕ, i<outputCount K A → NLAPolynomialDegree.readComplex f.memory (productBase K A B) i=(g*T).coeff i) ∧
      (∀ x : ℕ, x<productBase K A B ∨ workspaceEnd radix K A B≤x → f.memory x=s.memory x) ∧
      (∀ i : ℕ, 40100 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 42 ≤ r → f.registers r=s.registers r) := by
  obtain ⟨he0,hpu,hcu,hmu,hru,h0,h15,h16,h17,h18⟩:=product_arguments_call radix K source A B s hp h
  let u:=prepared radix 7 productAssignments s
  have huMem : u.memory=s.memory := hmu
  have huReal : u.registers=s.registers := hru
  obtain ⟨t,v,he1,hpv,ht,hcv,hprod,hmv,hiv,hrv⟩:=product_call radix K source A B hk g T hg hT u hpu hcu
    h0 h15 h16 h17 h18 (by simpa only [huMem] using hG) (by simpa only [huMem] using hTW)
  obtain ⟨f,he2,hh,hpf,hf0,hf15,hf17,hf19,hmf,hrf,hif⟩:=return_correct radix K source A B v hpv hcv
  refine ⟨6+t+4,f,?_,hh,hpf,by omega,hf0,hf15,hf17,hf19,?_,?_,?_,?_⟩
  · rw [execute_add,execute_add,he0,Option.bind_some,he1,Option.bind_some];exact he2
  · intro i hi
    rw [hmf]
    apply hprod i
    unfold outputCount at hi
    have hp0:=padCount_positive K A
    omega
  · intro x hx
    exact (congrFun hmf x).trans ((hmv x hx).trans (congrFun huMem x))
  · intro i hi
    rw [hif i hi,hiv i (by omega)]
    change (run productAssignments {s with pc:=0}).indices i=({s with pc:=0}).indices i
    apply run_index_outside
    intro a ha
    have hw : ∀ a∈productAssignments,destination a<40000 := by simp [productAssignments,destination]
    have hb:=hw a ha
    omega
  · intro r hr
    rw [hrf,hrv r (by omega),huReal]

end NLAPhaseWeightSuffix
