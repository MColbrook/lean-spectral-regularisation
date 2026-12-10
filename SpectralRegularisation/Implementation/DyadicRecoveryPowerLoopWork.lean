module

public import SpectralRegularisation.Implementation.DyadicRecoveryPowerRoundWork

@[expose] public section

/-! Full finite K-round execution of the fixed modular-square loop. Every
child call is the concrete accepted program; the induction has no supplied
future execution, result, budget or invariant oracle. Initial construction
of the X coefficient array and final constant addition are separate leaves. -/
noncomputable section
set_option autoImplicit false
namespace NLADyadicRecoveryPowerLoop
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLADyadicRecoveryPowerProgram NLADyadicRecoveryPowerData NLADyadicRecoveryPowerAlgebra
open NLADyadicRecoveryPowerRound

theorem modulus_words_of_frame (m source B : ℕ) (hBefore : source+2*(m+1)≤B)
    (S : Polynomial ℂ) (s t : MachineState)
    (hWords : ∀ i < m+1,readComplex s.memory source i=S.coeff i)
    (hFrame : ∀ x,x < B → t.memory x=s.memory x) :
    ∀ i < m+1,readComplex t.memory source i=S.coeff i := by
  intro i hi
  rw [←hWords i hi]
  change Complex.mk (t.memory (source+2*i)) (t.memory (source+2*i+1))=
    Complex.mk (s.memory (source+2*i)) (s.memory (source+2*i+1))
  rw [hFrame _ (by omega),hFrame _ (by omega)]

theorem loop_from_stage (radix m K source B : ℕ) (hk : 2≤radix) (hm : 2≤m)
    (S : Polynomial ℂ) (hS : S.Monic) (hDegree : S.natDegree=m)
    (hSource : source+2*(m+1)≤B) :
    ∀ remaining j,j+remaining=K → ∀ s : MachineState,
      s.pc=address radix 3 → Cache radix m K source B j s →
      (∀ i < m,readComplex s.memory B i=(powerResidue S j).coeff i) →
      (∀ i < m+1,readComplex s.memory source i=S.coeff i) →
      ∃ ticks final,execute (rootProgram radix) ticks s=some final ∧
        final.pc=address radix 7 ∧
        ticks≤remaining*(NLABrentKungModularProductProgram.productClock radix m+10)+1 ∧
        Cache radix m K source B K final ∧
        (∀ i < m,readComplex final.memory B i=(powerResidue S K).coeff i) ∧
        (∀ x,x < B ∨ workspaceEnd radix m B≤x → final.memory x=s.memory x) ∧
        (∀ r,2560≤r → r≠32004 → final.indices r=s.indices r) ∧
        (∀ r,32≤r → final.registers r=s.registers r) := by
  intro remaining
  induction remaining with
  | zero =>
    intro j hj s hpc hCache hWords hModulus
    have hjK : j=K := by omega
    subst j
    let final : MachineState := {s with pc:=address radix 7}
    refine ⟨1,final,?_,rfl,by simp,hCache.transfer (fun _ _=>rfl),hWords,?_,?_,?_⟩
    · simpa only [hCache.counter,hCache.depth,lt_self_iff_false,if_false] using guard_execute radix s hpc
    · intro x hx; rfl
    · intro r hr hne; rfl
    · intro r hr; rfl
  | succ remaining ih =>
    intro j hj s hpc hCache hWords hModulus
    have hjK : j < K := by omega
    obtain ⟨t,u,hRun,hPc,hTicks,hUC,hUW,hUM,hUI,hUR⟩:=
      round_execute radix m K source B j hk hm S hS hDegree hSource s hpc hCache hjK hWords hModulus
    have hUModulus : ∀ i < m+1,readComplex u.memory source i=S.coeff i :=
      modulus_words_of_frame m source B hSource S s u hModulus (fun x hx=>hUM x (Or.inl hx))
    obtain ⟨t',final,hRun',hPc',hTicks',hFC,hFW,hFM,hFI,hFR⟩:=
      ih (j+1) (by omega) u hPc hUC hUW hUModulus
    refine ⟨t+t',final,NLAScalarTrialSelector.execute_trans _ t t' s u final hRun hRun',
      hPc',?_,hFC,hFW,?_,?_,?_⟩
    · calc
        t+t'≤(NLABrentKungModularProductProgram.productClock radix m+10)+
          (remaining*(NLABrentKungModularProductProgram.productClock radix m+10)+1) :=
          Nat.add_le_add hTicks hTicks'
        _=(remaining+1)*(NLABrentKungModularProductProgram.productClock radix m+10)+1 := by ring
    · intro x hx
      exact (hFM x hx).trans (hUM x hx)
    · intro r hr hne
      exact (hFI r hr hne).trans (hUI r hr hne)
    · intro r hr
      exact (hFR r hr).trans (hUR r hr)

end NLADyadicRecoveryPowerLoop
end
