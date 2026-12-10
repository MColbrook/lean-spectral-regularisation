module

public import SpectralRegularisation.Implementation.PhaseWeightPrefixWork
public import SpectralRegularisation.Implementation.PhaseWeightPaddingWork
public import SpectralRegularisation.Implementation.PhaseWeightSuffixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseWeightExecution
open DeterministicSpectralRegularisation NLAPhaseWeightProgram NLAPhaseWeightCode NLAPhaseWeightLayout
open NLAPhaseWeightPrefix NLAPhaseWeightPadding NLAPhaseWeightSuffix

def weightClock (radix K A : ℕ) : ℕ :=
  NLAToomRootExecution.rootClock radix (padCount K A)+1068*A+38*padCount K A+100

theorem weightProgram_correct (radix K source B : ℕ) (hk : 2 ≤ radix)
    (g : Polynomial ℂ) (c0 : ℂ) (hg : g.natDegree<K) (hSource : source+2*K≤B)
    (s : MachineState) (hp : s.pc=0) (hK : s.indices 40000=K) (hS : s.indices 40001=source)
    (hB : s.indices 40002=B) (hInput : NLAExponentialWeightCoefficientProgram.coefficientInput s=c0)
    (hG : ∀ i : ℕ, i<K → NLAPolynomialDegree.readComplex s.memory source i=g.coeff i) :
    ∃ A exponent ticks f,A=2^exponent ∧ execute (weightProgram radix) ticks s=some f ∧
      Halted (weightProgram radix) f ∧ f.pc=address radix 8+4 ∧ ticks≤weightClock radix K A ∧
      f.indices 0=outputCount K A ∧ f.indices 15=productBase K A B ∧
      f.indices 17=workspaceEnd radix K A B ∧ f.indices 19=A ∧
      1 ≤ A ∧ NLADyadicWeightBudget.coordinateBudget c0≤(A:ℝ) ∧
      (A:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget c0 ∧
      (∀ i : ℕ, i<outputCount K A → NLAPolynomialDegree.readComplex f.memory (productBase K A B) i=
        (g*NLAExponentialWeightApproximation.weightPolynomial c0 (64*A)).coeff i) ∧
      (g*NLAExponentialWeightApproximation.weightPolynomial c0 (64*A)).degree<(outputCount K A:WithBot ℕ) ∧
      (∀ x : ℕ, x<B ∨ workspaceEnd radix K A B≤x → f.memory x=s.memory x) ∧
      (∀ i : ℕ, 40100 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 42 ≤ r → f.registers r=s.registers r) := by
  obtain ⟨A,exponent,t0,u,hA,he0,hpu,hcu,h0,h1,h16,h17,hPos,hLower,hUpper,ht0,hTu,hmu,hiu,hru⟩:=
    prefix_correct radix K source B c0 s hp hK hS hB hInput
  have hgd : g.degree<(K:WithBot ℕ) := Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hg)
  have hTd : (NLAExponentialWeightApproximation.weightPolynomial c0 (64*A)).degree<(taylorCount A:WithBot ℕ) := by
    have hn:=NLAExponentialWeightApproximation.weightPolynomial_natDegree c0 (64*A)
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast (show
      (NLAExponentialWeightApproximation.weightPolynomial c0 (64*A)).natDegree<taylorCount A by
        unfold taylorCount;omega))
  have hGu : ∀ i : ℕ, i<K → NLAPolynomialDegree.readComplex u.memory source i=g.coeff i := by
    intro i hi
    have hRe:=hmu (source+2*i) (Or.inl (by omega))
    have hIm:=hmu (source+2*i+1) (Or.inl (by omega))
    exact (NLAPolynomialPadCopy.readComplex_congr source i hRe hIm).trans (hG i hi)
  obtain ⟨t1,v,he1,hpv,ht1,hcv,hGv,hTv,hmv,hiv,hrv⟩:=padding_correct radix K source A B
    g (NLAExponentialWeightApproximation.weightPolynomial c0 (64*A)) hgd hTd hSource u hpu hcu h0 h1 h16 h17 hGu hTu
  have hgPad : g.degree<(padCount K A:WithBot ℕ) := hgd.trans_le (by exact_mod_cast (source_counts_le K A).1)
  have hTPad : (NLAExponentialWeightApproximation.weightPolynomial c0 (64*A)).degree<(padCount K A:WithBot ℕ) :=
    hTd.trans_le (by exact_mod_cast (source_counts_le K A).2)
  obtain ⟨t2,f,he2,hh,hpf,ht2,hf0,hf15,hf17,hf19,hprod,hmf,hif,hrf⟩:=product_suffix radix K source A B hk
    g (NLAExponentialWeightApproximation.weightPolynomial c0 (64*A)) hgPad hTPad v hpv hcv hGv hTv
  refine ⟨A,exponent,t0+t1+t2,f,hA,?_,hh,hpf,?_,hf0,hf15,hf17,hf19,hPos,hLower,hUpper,hprod,
    product_degree K A g c0 hg,?_,?_,?_⟩
  · rw [execute_add,execute_add,he0,Option.bind_some,he1,Option.bind_some];exact he2
  · unfold weightClock;omega
  · intro x hx
    have hprodOutside : x<productBase K A B ∨ workspaceEnd radix K A B≤x := by
      rcases hx with hx|hx
      · exact Or.inl (by unfold productBase taylorPad gPad;omega)
      · exact Or.inr hx
    have hpadOutside : x<B ∨ productBase K A B≤x := by
      rcases hx with hx|hx
      · exact Or.inl hx
      · exact Or.inr (by unfold workspaceEnd scratchBase at hx;omega)
    have hTaylorOutside : x<B ∨ B+2*taylorCount A≤x := by
      rcases hx with hx|hx
      · exact Or.inl hx
      · exact Or.inr (by unfold workspaceEnd scratchBase productBase taylorPad gPad at hx;omega)
    exact (hmf x hprodOutside).trans ((hmv x hpadOutside).trans (hmu x hTaylorOutside))
  · intro i hi
    exact (hif i hi).trans ((hiv i hi).trans (hiu i hi))
  · intro r hr
    exact (hrf r hr).trans ((hrv r hr).trans (hru r hr))

end NLAPhaseWeightExecution
