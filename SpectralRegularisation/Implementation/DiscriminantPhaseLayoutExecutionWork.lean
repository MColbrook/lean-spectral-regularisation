module

public import SpectralRegularisation.Implementation.DiscriminantPhaseLayoutPrefixWork
public import SpectralRegularisation.Implementation.DiscriminantPhaseAlgebraWork
public import SpectralRegularisation.Implementation.DiscriminantPhaseSetupWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLADiscriminantPhaseLayoutExecution
open DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend NLAPolynomialDegree
open NLADiscriminantPhaseLayout NLADiscriminantPhaseAlgebra NLADiscriminantPhaseSetup
open NLAPhaseWeightWords NLAExponentialWeightCoefficientProgram

theorem phase_after_prefix (layout : Layout) (gClock : ℝ) (k n m ps qs nodes B : ℕ)
    (hk : 2 ≤ k) (hn : 2 ≤ n) (hm : m ≤ n) (p q : Polynomial ℂ)
    (hMonic : p.Monic) (hSep : p.Separable) (hDegree : p.natDegree=n) (hStrict : q.natDegree<n)
    (r : ℝ) (c : ℂ) (s : MachineState) (hp : s.pc=0)
    (hN : s.indices 40400=n+1) (hQ : s.indices 40401=n+1) (hCount : s.indices 40402=m)
    (hPS : s.indices 40404=ps) (hQS : s.indices 40405=qs) (hNodes : s.indices 40406=nodes)
    (hnWord : s.indices 40500=n) (hr : s.registers 43=r) (hClose : ‖coefficientInput s-c‖ ≤ 1/100)
    (hPBefore : ps+2*(n+1) ≤ B) (hQBefore : qs+2*(n+1) ≤ B) (hNodesBefore : nodes+2*m ≤ B)
    (hPWords : ∀ i<n+1,readComplex s.memory ps i=p.coeff i)
    (hQWords : ∀ i<n+1,readComplex s.memory qs i=q.coeff i)
    (g : Polynomial ℂ) (scale : ℂ) (K gs F tpre : ℕ) (v : MachineState)
    (H : NLADiscriminantPhaseLayoutPrefix.PrefixOutput layout gClock k n B K gs F tpre p q g scale s v) :
    ∃ Ab eb A ea ticks f j z, 0<K ∧ K ≤ 4*n+3 ∧ B ≤ F ∧ Ab=2^eb ∧ A=2^ea ∧
      execute (layoutProgram layout k) ticks s=some f ∧ Halted (layoutProgram layout k) f ∧
      (ticks:ℝ) ≤ gClock+
        (3*eb+20+NLAFastWeightedPhaseProgram.wholeClock k K A (n+1) (n+1) m (2*n):ℕ)+10 ∧
      f.indices 1=j ∧ j ≤ 2*n ∧ f.indices 40519=Ab ∧
      1 ≤ Ab ∧ NLADyadicWeightBudget.coordinateBudget (coefficientInput s) ≤ (Ab:ℝ) ∧
      (Ab:ℝ) ≤ 2*NLADyadicWeightBudget.coordinateBudget (coefficientInput s) ∧ A ≤ 2*Ab ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=(r:ℂ)*z ∧
      (1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1+1/(500*(NLAFastComputedPhaseProgram.degreeBudget K Ab:ℝ))) ∧
      (∀ w : ℂ,‖w‖=1 → (9/10:ℝ)*‖(p-Polynomial.C ((r:ℂ)*w)*q).discr*Complex.exp ((-c)*w)‖ ≤
        ‖(p-Polynomial.C (⟨f.registers 4,f.registers 5⟩:ℂ)*q).discr*Complex.exp ((-c)*z)‖) ∧
      (∀ i<m,‖p.eval (readComplex s.memory nodes i)‖/
          (10*NLAWeightedPhaseTrials.weightedDenominator n (NLAFastComputedPhaseProgram.degreeBudget K Ab)) ≤
        ‖p.eval (readComplex s.memory nodes i)-(⟨f.registers 4,f.registers 5⟩:ℂ)*q.eval (readComplex s.memory nodes i)‖) ∧
      (∀ x : ℕ,x<B ∨ max F (NLAFastWeightedPhaseProgram.wholeEnd k K A (n+1) (n+1) m (2*n) F) ≤ x →
        f.memory x=s.memory x) ∧
      (∀ i : ℕ,40520 ≤ i → f.indices i=s.indices i) ∧ (∀ v : ℕ,73 ≤ v → f.registers v=s.registers v) := by
  have hPrefix : ∀ x<B,v.memory x=s.memory x := fun x hx=>H.memory x (Or.inl hx)
  have hcV:=H.c0
  have hGPoly : coefficientPolynomial v.memory gs K=g := by
    apply coefficientPolynomial_of_words _ _ _ g H.degree
    exact H.words
  have hpDeg : p.degree<((n+1):WithBot ℕ) := Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast (show p.natDegree<n+1 by omega))
  have hqDeg : q.degree<((n+1):WithBot ℕ) := Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast (show q.natDegree<n+1 by omega))
  have hPPoly : coefficientPolynomial v.memory ps (n+1)=p := by
    apply coefficientPolynomial_of_words _ _ _ p hpDeg
    intro i hi
    exact (readComplex_eq_of_prefix s.memory v.memory ps (n+1) B i hPBefore hi hPrefix).trans (hPWords i hi)
  have hQPoly : coefficientPolynomial v.memory qs (n+1)=q := by
    apply coefficientPolynomial_of_words _ _ _ q hqDeg
    intro i hi
    exact (readComplex_eq_of_prefix s.memory v.memory qs (n+1) B i hQBefore hi hPrefix).trans (hQWords i hi)
  have hNodeV : ∀ i<m,readComplex v.memory nodes i=readComplex s.memory nodes i := by
    intro i hi;exact readComplex_eq_of_prefix s.memory v.memory nodes m B i hNodesBefore hi hPrefix
  obtain ⟨Ab,eb,A,ea,tp,f,j,z,hAb,hA,heP,hsP,htP,hj,hjM,hAbF,hJF,hAbPos,hAbLow,hAbUp,hAA,hPhysical,hNorm,hRetain,hSafe,hmP,hiP,hrP⟩:=
    NLAFastComputedPhaseExecution.computedProgram_words_in_caller (beforePhase layout) [] .halt
      k K (n+1) (n+1) m n gs ps qs nodes F
      hk hn hm H.count_positive r c v H.pc H.count H.source H.arena
      ((H.metadata _ (by decide) (by decide)).trans hN) ((H.metadata _ (by decide) (by decide)).trans hQ)
      ((H.metadata _ (by decide) (by decide)).trans hCount) ((H.metadata _ (by decide) (by decide)).trans hPS)
      ((H.metadata _ (by decide) (by decide)).trans hQS) ((H.metadata _ (by decide) (by decide)).trans hNodes)
      ((H.metadata _ (by decide) (by decide)).trans hnWord) (H.radius.trans hr) (by simpa only [hcV] using hClose)
      H.source_end (hPBefore.trans (by have h:=H.source_after;have hE:=H.source_end;omega)) (hQBefore.trans (by have h:=H.source_after;have hE:=H.source_end;omega)) (hNodesBefore.trans (by have h:=H.source_after;have hE:=H.source_end;omega))
  rw [←as_phase_embed layout k] at heP hsP
  have hhP : Halted (layoutProgram layout k) f := halted_of_fetch _ _ hsP
  rw [hGPoly] at hRetain
  simp only [hPPoly,hQPoly] at hSafe
  simp only [hcV] at hAbLow hAbUp
  have hTrue:=discriminant_retention_of_scaled p q g scale c z (⟨f.registers 4,f.registers 5⟩:ℂ) r H.identity hPhysical hRetain
  refine ⟨Ab,eb,A,ea,tpre+tp,f,j,z,H.count_positive,H.count_bound,?_,hAb,hA,?_,hhP,?_,hj,hjM,hAbF,hAbPos,hAbLow,hAbUp,hAA,hPhysical,hNorm,hTrue,?_,?_,?_,?_⟩
  · have h:=H.source_after;have hE:=H.source_end;omega
  · rw [execute_add,H.execution,Option.bind_some];exact heP
  · have htPR : (tp:ℝ) ≤ (3*eb+20+NLAFastWeightedPhaseProgram.wholeClock k K A (n+1) (n+1) m (2*n):ℕ) := by exact_mod_cast htP
    push_cast at htPR ⊢
    linarith only [H.clock,htPR]
  · intro i hi;simpa only [hNodeV i hi] using hSafe i hi
  · intro x hx
    have hGFrame : x<B ∨ F ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl hx
      · exact Or.inr ((le_max_left _ _).trans hx)
    have hPFrame : x<F ∨ NLAFastWeightedPhaseProgram.wholeEnd k K A (n+1) (n+1) m (2*n) F ≤ x := by
      rcases hx with hx|hx
      · left;have h:=H.source_after;have hE:=H.source_end;omega
      · exact Or.inr ((le_max_right _ _).trans hx)
    exact (hmP x hPFrame).trans (H.memory x hGFrame)
  · intro i hi;exact (hiP i hi).trans (H.metadata i (by omega) (by omega))
  · intro i hi;exact (hrP i (by omega)).trans (H.reals i hi)

end NLADiscriminantPhaseLayoutExecution
