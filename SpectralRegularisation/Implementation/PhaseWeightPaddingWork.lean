module

public import SpectralRegularisation.Implementation.PhaseWeightArgumentsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseWeightPadding
open DeterministicSpectralRegularisation NLAPhaseWeightProgram NLAPhaseWeightCode
open NLAPhaseWeightLayout NLAPhaseWeightMetadata NLAPhaseWeightPadCalls NLAPhaseWeightArguments

theorem padding_correct (radix K source A B : ℕ) (g T : Polynomial ℂ)
    (hg : g.degree<(K:WithBot ℕ)) (hT : T.degree<(taylorCount A:WithBot ℕ))
    (hSource : source+2*K≤B) (s : MachineState) (hp : s.pc=address radix 3)
    (hCache : Cache radix K source A B s)
    (h0 : s.indices 0=padCount K A) (h1 : s.indices 1=K)
    (h16 : s.indices 16=source) (h17 : s.indices 17=gPad A B)
    (hG : ∀ i : ℕ, i<K → NLAPolynomialDegree.readComplex s.memory source i=g.coeff i)
    (hTW : ∀ i : ℕ, i<taylorCount A → NLAPolynomialDegree.readComplex s.memory B i=T.coeff i) :
    ∃ ticks f,execute (weightProgram radix) ticks s=some f ∧ f.pc=address radix 6 ∧
      ticks≤38*padCount K A+61 ∧ Cache radix K source A B f ∧
      (∀ i : ℕ, i<padCount K A → NLAPolynomialDegree.readComplex f.memory (gPad A B) i=g.coeff i) ∧
      (∀ i : ℕ, i<padCount K A → NLAPolynomialDegree.readComplex f.memory (taylorPad K A B) i=T.coeff i) ∧
      (∀ x : ℕ, x<B ∨ productBase K A B≤x → f.memory x=s.memory x) ∧
      (∀ i : ℕ, 40100 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 42 ≤ r → f.registers r=s.registers r) := by
  have hgBefore : source+2*K≤gPad A B := by unfold gPad;omega
  obtain ⟨t0,u,he0,hpu,ht0,hcu,hgu,hmu,hiu,hru⟩:=
    padding_call radix K source A B 3 4 (padCount K A) K source (gPad A B) (by decide) rfl g hg
      (source_counts_le K A).1 hgBefore s hp hCache h0 h1 h16 h17 hG
  obtain ⟨he1,hpv,hcv,hmv,hrv,hv0,hv1,hv16,hv17⟩:=taylor_arguments_call radix K source A B u hpu hcu
  let v:=prepared radix 5 taylorPadAssignments u
  have hTBefore : B+2*taylorCount A≤taylorPad K A B := by unfold taylorPad gPad;omega
  have hTv : ∀ i : ℕ, i<taylorCount A → NLAPolynomialDegree.readComplex v.memory B i=T.coeff i := by
    intro i hi
    rw [hmv]
    have hRe:=hmu (B+2*i) (Or.inl (by unfold gPad;omega))
    have hIm:=hmu (B+2*i+1) (Or.inl (by unfold gPad;omega))
    exact (NLAPolynomialPadCopy.readComplex_congr B i hRe hIm).trans (hTW i hi)
  obtain ⟨t2,f,he2,hpf,ht2,hcf,hTf,hmf,hif,hrf⟩:=
    padding_call radix K source A B 5 6 (padCount K A) (taylorCount A) B (taylorPad K A B)
      (by decide) rfl T hT (source_counts_le K A).2 hTBefore v hpv hcv hv0 hv1 hv16 hv17 hTv
  refine ⟨t0+5+t2,f,?_,hpf,by omega,hcf,?_,hTf,?_,?_,?_⟩
  · rw [execute_add,execute_add,he0,Option.bind_some,he1,Option.bind_some];exact he2
  · intro i hi
    have hRe:=hmf (gPad A B+2*i) (Or.inl (by unfold taylorPad;omega))
    have hIm:=hmf (gPad A B+2*i+1) (Or.inl (by unfold taylorPad;omega))
    have hc:=NLAPolynomialPadCopy.readComplex_congr (gPad A B) i hRe hIm
    rw [hmv] at hc
    exact hc.trans (hgu i hi)
  · intro x hx
    have hfx : x<taylorPad K A B ∨ taylorPad K A B+2*padCount K A≤x := by
      rcases hx with hx|hx
      · exact Or.inl (by unfold taylorPad gPad;omega)
      · exact Or.inr (by simpa only [productBase] using hx)
    have hux : x<gPad A B ∨ gPad A B+2*padCount K A≤x := by
      rcases hx with hx|hx
      · exact Or.inl (by unfold gPad;omega)
      · exact Or.inr (by unfold productBase taylorPad at hx;omega)
    exact (hmf x hfx).trans ((congrFun hmv x).trans (hmu x hux))
  · intro i hi
    rw [hif i (by omega)]
    change (prepared radix 5 taylorPadAssignments u).indices i=s.indices i
    have hpv' : (prepared radix 5 taylorPadAssignments u).indices i=u.indices i := by
      change (NLANaturalIndexCode.run taylorPadAssignments {u with pc:=0}).indices i=({u with pc:=0}).indices i
      apply NLANaturalIndexCode.run_index_outside
      intro a ha
      have hw : ∀ a∈taylorPadAssignments,NLANaturalIndexCode.destination a<40000 := by
        simp [taylorPadAssignments,NLANaturalIndexCode.destination]
      have hb:=hw a ha
      omega
    exact hpv'.trans (hiu i (by omega))
  · intro r hr
    rw [hrf r (by omega),hrv]
    exact hru r (by omega)

end NLAPhaseWeightPadding
