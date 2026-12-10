module

public import SpectralRegularisation.Implementation.DyadicRecoveryPowerInitialWork

@[expose] public section

/-! Ordinary-input initialization: derive the metadata, actually clear the
2m-word destination and write X. No supplied initialized coefficient table. -/
noncomputable section
set_option autoImplicit false
namespace NLADyadicRecoveryPowerInitialization
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLADyadicRecoveryPowerProgram NLADyadicRecoveryPowerData NLADyadicRecoveryPowerInitial

theorem initialization_execute (radix m K source B : ℕ) (hm : 2≤m)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 32000=m)
    (hK : s.indices 32001=K) (hS : s.indices 32002=source) (hB : s.indices 32003=B) :
    ∃ ticks final,execute (rootProgram radix) ticks s=some final ∧
      final.pc=address radix 3 ∧ ticks≤8*m+23 ∧ Cache radix m K source B 0 final ∧
      (∀ i < m,readComplex final.memory B i=(Polynomial.X:Polynomial ℂ).coeff i) ∧
      (∀ x,x < B ∨ B+2*m≤x → final.memory x=s.memory x) ∧
      (∀ r,4≤r → (∀ a∈initialAssignments radix,r≠destination a) → final.indices r=s.indices r) ∧
      (∀ r,1≤r → final.registers r=s.registers r) := by
  let a:=prepared radix 0 1 (initialAssignments radix) s
  obtain ⟨hSetup,hApc,hACache,hAMemory,hAReals⟩:=
    initial_setup_execute radix m K source B s hpc hM hK hS hB
  obtain ⟨hCount,hBase⟩:=initial_zero_arguments radix m B s hM hB
  obtain ⟨t,u,hZeroRun,hZeroHalt,hZeroPc,hZeroWords,hZeroMemory,hZeroCount,hZeroIndices,hZeroReals,hZeroTicks⟩:=
    NLAZeroWordArray.zeroProgram_correct (2*m) B {a with pc:=0} rfl hCount hBase
  let z:=callResult radix 1 2 u
  have hZRun : execute (rootProgram radix) (t+1) a=some z :=
    execute_call radix 1 2 _ (by decide) rfl a u hApc t hZeroRun hZeroHalt
  have hZCache : Cache radix m K source B 0 z := by
    apply hACache.transfer
    intro r hr
    exact hZeroIndices r (by omega)
  let v:=initialXState {z with pc:=0}
  let final:=callResult radix 2 3 v
  have hXRun : execute (rootProgram radix) 3 z=some final :=
    execute_call radix 2 3 _ (by decide) rfl z v rfl 2
      (initialX_execute {z with pc:=0} rfl) (initialX_halted {z with pc:=0})
  have hAll0:=NLAScalarTrialSelector.execute_trans _ 14 (t+1) s a z hSetup hZRun
  have hAll:=NLAScalarTrialSelector.execute_trans _ (14+(t+1)) 3 s z final hAll0 hXRun
  have hFinalCache : Cache radix m K source B 0 final := hZCache.transfer (fun _ _=>rfl)
  have hFinalWords : ∀ i < m,readComplex final.memory B i=(Polynomial.X:Polynomial ℂ).coeff i :=
    initialX_words m B hm {z with pc:=0} hZCache.coefficientOne hZeroWords
  refine ⟨14+(t+1)+3,final,hAll,rfl,by omega,hFinalCache,hFinalWords,?_,?_,?_⟩
  · intro x hx
    have hPointer : u.indices 32016=B+2 := hZCache.coefficientOne
    have hne : x≠B+2 := by rcases hx with hx|hx <;> omega
    change (Function.update u.memory (u.indices 32016) 1) x=s.memory x
    rw [hPointer,Function.update_of_ne hne]
    exact (hZeroMemory x hx).trans (congrFun hAMemory x)
  · intro r hr hOutside
    have hAIndex : a.indices r=s.indices r := by
      change (run (initialAssignments radix) {s with pc:=0}).indices r=s.indices r
      exact run_index_outside _ _ _ hOutside
    change u.indices r=s.indices r
    exact (hZeroIndices r hr).trans hAIndex
  · intro r hr
    have hne : r≠0 := by omega
    change (Function.update u.registers 0 1) r=s.registers r
    rw [Function.update_of_ne hne]
    exact (hZeroReals r hr).trans (congrFun hAReals r)

end NLADyadicRecoveryPowerInitialization
end
