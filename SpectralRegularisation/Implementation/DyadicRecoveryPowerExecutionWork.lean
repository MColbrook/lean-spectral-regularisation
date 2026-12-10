module

public import SpectralRegularisation.Implementation.DyadicRecoveryPowerInitializationWork
public import SpectralRegularisation.Implementation.DyadicRecoveryPowerLoopWork
public import SpectralRegularisation.Implementation.DyadicRecoveryPowerFinishWork

@[expose] public section

/-! A complete ordinary-input denominator frontend. The single fixed code
initializes X, executes exactly K modular squares, adds one and returns its
actual ordinary coefficient row. K is an ordinary depth input here; deriving
it from error bits belongs to the separately charged top-level frontend.
No array has length 2^K and no inverse or Laurent row is assumed here. -/
noncomputable section
set_option autoImplicit false
namespace NLADyadicRecoveryPowerExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLADyadicRecoveryPowerProgram NLADyadicRecoveryPowerData NLADyadicRecoveryPowerAlgebra
open NLADyadicRecoveryPowerInitialization NLADyadicRecoveryPowerLoop NLADyadicRecoveryPowerFinish

def indexScratch : List ℕ := [32004,32005,32006,32007,32013,32014,32015,32016,32017,32018,32019]

theorem rootProgram_correct (radix m K source B : ℕ) (hk : 2≤radix) (hm : 2≤m)
    (S : Polynomial ℂ) (hS : S.Monic) (hDegree : S.natDegree=m)
    (hSeparate : source+2*(m+1)≤B) (s : MachineState) (hpc : s.pc=0)
    (hM : s.indices 32000=m) (hK : s.indices 32001=K)
    (hSource : s.indices 32002=source) (hB : s.indices 32003=B)
    (hWords : ∀ i < m+1,readComplex s.memory source i=S.coeff i) :
    ∃ ticks final,execute (rootProgram radix) ticks s=some final ∧
      ticks≤rootClock radix m K ∧ Halted (rootProgram radix) final ∧
      final.pc=address radix 9 ∧ final.indices 0=m ∧ final.indices 16=B ∧
      final.indices 17=workspaceEnd radix m B ∧
      (∀ i < m,readComplex final.memory B i=((1+Polynomial.X^(2^K))%S).coeff i) ∧
      (∀ x,x < B ∨ workspaceEnd radix m B≤x → final.memory x=s.memory x) ∧
      (∀ r,2560≤r → r∉indexScratch → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  obtain ⟨t,u,hInit,hPc,hInitTicks,hCache,hX,hMem,hIdx,hReal⟩:=
    initialization_execute radix m K source B hm s hpc hM hK hSource hB
  have hInitialResidue : ∀ i < m,readComplex u.memory B i=(powerResidue S 0).coeff i := by
    rw [powerResidue_zero S m hS hDegree hm]
    exact hX
  have hModulus : ∀ i < m+1,readComplex u.memory source i=S.coeff i :=
    modulus_words_of_frame m source B hSeparate S s u hWords (fun x hx=>hMem x (Or.inl hx))
  obtain ⟨q,v,hLoop,hLoopPc,hLoopTicks,hFinalCache,hResidue,hLoopMem,hLoopIdx,hLoopReal⟩:=
    loop_from_stage radix m K source B hk hm S hS hDegree hSeparate K 0 (by omega)
      u hPc hCache hInitialResidue hModulus
  obtain ⟨final,hFinish,hHalt,hEnd,hCount,hBase,hFront,hResult,hFinishMem,hFinishIdx,hFinishReal⟩:=
    finish_execute radix m K source B (powerResidue S K) v hLoopPc hFinalCache hResidue
  have hFirst:=NLAScalarTrialSelector.execute_trans _ t q s u v hInit hLoop
  have hAll:=NLAScalarTrialSelector.execute_trans _ (t+q) 9 s v final hFirst hFinish
  have hSpan : B+2*m≤workspaceEnd radix m B := by
    have hMul:=Nat.mul_le_mul_right m (show 2≤335*radix+54 by omega)
    unfold workspaceEnd
    omega
  refine ⟨t+q+9,final,hAll,?_,hHalt,hEnd,hCount,hBase,hFront,?_,?_,?_,?_⟩
  · unfold rootClock
    omega
  · intro i hi
    have h:=hResult i hi
    change readComplex final.memory B i=(denominator S K).coeff i at h
    rw [denominator_eq_mod S m K hS hDegree (by omega)] at h
    exact h
  · intro x hx
    have hNe : x≠B := by rcases hx with hx|hx <;> omega
    have hInitOut : x < B ∨ B+2*m≤x := by rcases hx with hx|hx <;> omega
    exact (hFinishMem x hNe).trans ((hLoopMem x hx).trans (hMem x hInitOut))
  · intro r hr hOutside
    have hNe : r≠32004 := by
      intro hEq
      subst r
      simp [indexScratch] at hOutside
    have hInitialOutside : ∀ a∈initialAssignments radix,r≠destination a := by
      intro a ha
      simp only [initialAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [destination] <;> simp_all [indexScratch] <;> omega
    exact (hFinishIdx r hr).trans ((hLoopIdx r hr hNe).trans (hIdx r (by omega) hInitialOutside))
  · intro r hr
    exact (hFinishReal r (by omega)).trans ((hLoopReal r hr).trans (hReal r (by omega)))

end NLADyadicRecoveryPowerExecution
end
