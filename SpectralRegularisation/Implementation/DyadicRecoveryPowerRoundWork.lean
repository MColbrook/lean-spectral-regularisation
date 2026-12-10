module

public import SpectralRegularisation.Implementation.DyadicRecoveryPowerDataWork

@[expose] public section

/-! One genuine modular-square iteration of the SAME fixed code. The local
input remainder model is inherited from the prior executed iteration; this
module derives the next array and trace by the concrete accepted backend. -/
noncomputable section
set_option autoImplicit false
namespace NLADyadicRecoveryPowerRound
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLADyadicRecoveryPowerProgram NLADyadicRecoveryPowerData NLADyadicRecoveryPowerAlgebra

theorem square_setup_index_frame (radix : ℕ) (s : MachineState) (r : ℕ) (hr : 2560≤r) :
    (prepared radix 4 5 squareAssignments s).indices r=s.indices r := by
  change (run squareAssignments {s with pc:=0}).indices r=s.indices r
  apply run_index_outside
  intro a ha
  simp [squareAssignments] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega

theorem modular_workspace_eq (radix m B : ℕ) :
    NLABrentKungModularProductProgram.workspaceEnd radix m (B+2*m)=workspaceEnd radix m B := by
  simp only [NLABrentKungModularProductProgram.workspaceEnd,workspaceEnd]
  ring

theorem round_execute (radix m K source B j : ℕ) (hk : 2≤radix) (hm : 2≤m)
    (S : Polynomial ℂ) (hS : S.Monic) (hDegree : S.natDegree=m)
    (hSource : source+2*(m+1)≤B) (s : MachineState)
    (hpc : s.pc=address radix 3) (hCache : Cache radix m K source B j s) (hj : j<K)
    (hWords : ∀ i < m,readComplex s.memory B i=(powerResidue S j).coeff i)
    (hModulus : ∀ i < m+1,readComplex s.memory source i=S.coeff i) :
    ∃ ticks final,execute (rootProgram radix) ticks s=some final ∧
      final.pc=address radix 3 ∧ ticks≤NLABrentKungModularProductProgram.productClock radix m+10 ∧
      Cache radix m K source B (j+1) final ∧
      (∀ i < m,readComplex final.memory B i=(powerResidue S (j+1)).coeff i) ∧
      (∀ x,x < B ∨ workspaceEnd radix m B≤x → final.memory x=s.memory x) ∧
      (∀ r,2560≤r → r≠32004 → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  let g : MachineState := {s with pc:=address radix 4}
  let a:=prepared radix 4 5 squareAssignments g
  have hCG : Cache radix m K source B j g := hCache.transfer (fun _ _=>rfl)
  have hCA : Cache radix m K source B j a := square_cache hCG
  obtain ⟨hE,hLeft,hRight,hMBase,hOut,hWork⟩:=square_arguments hCG
  have hApc : a.pc=address radix 5 := rfl
  have hAWords : ∀ i < m,readComplex a.memory B i=(powerResidue S j).coeff i := by
    simpa only [a,prepared_memory] using hWords
  have hAModulus : ∀ i < m+1,readComplex a.memory source i=S.coeff i := by
    simpa only [a,prepared_memory] using hModulus
  have hSupport:=powerResidue_degree S m j hS hDegree
  obtain ⟨t,u,hRun,hHalt,hPc,hTicks,hCount,hPointer,hFront,hUWords,hUMemory,hUIndices,hUReals⟩:=
    NLABrentKungModularProductExecution.modularProductProgram_correct radix m B B source B (B+2*m)
      hk (by omega) (by omega) (by omega) (by omega) (by omega)
      (powerResidue S j) (powerResidue S j) S hS hDegree hSupport hSupport
      {a with pc:=0} rfl hE hLeft hRight hMBase hOut hWork hAWords hAWords hAModulus
  let v:=callResult radix 5 6 u
  let final:=advancedState radix v
  have hCV : Cache radix m K source B j v := by
    apply hCA.transfer
    intro r hr
    exact hUIndices r hr
  have hGuard : execute (rootProgram radix) 1 s=some g := by
    have h:=guard_execute radix s hpc
    simpa only [hCache.counter,hCache.depth,if_pos hj] using h
  have hSetup : execute (rootProgram radix) 7 g=some a := by
    have h:=prepared_execute radix 4 5 squareAssignments (by decide) rfl g rfl
    simpa [a,squareAssignments] using h
  have hProduct : execute (rootProgram radix) (t+1) a=some v :=
    execute_call radix 5 6 _ (by decide) rfl a u hApc t hRun hHalt
  have hAdvance : execute (rootProgram radix) 1 v=some final :=
    increment_execute radix v rfl hCV.one
  have hFirst:=NLAScalarTrialSelector.execute_trans _ 1 7 s g a hGuard hSetup
  have hSecond:=NLAScalarTrialSelector.execute_trans _ 8 (t+1) s a v hFirst hProduct
  have hAll:=NLAScalarTrialSelector.execute_trans _ (8+(t+1)) 1 s v final hSecond hAdvance
  refine ⟨t+10,final,?_,rfl,by omega,hCV.advance,?_,?_,?_,?_⟩
  · simpa only [show 8+(t+1)+1=t+10 by omega] using hAll
  · intro i hi
    change readComplex u.memory B i=(powerResidue S (j+1)).coeff i
    simpa only [powerResidue_square] using hUWords i hi
  · intro x hx
    have hFrontLower : B+2*m≤workspaceEnd radix m B := by
      rw [←modular_workspace_eq radix m B]
      simp only [NLABrentKungModularProductProgram.workspaceEnd]
      omega
    have h1 : x < B ∨ B+2*m≤x := by rcases hx with hx|hx <;> omega
    have h2 : x < B+2*m ∨ NLABrentKungModularProductProgram.workspaceEnd radix m (B+2*m)≤x := by
      rw [modular_workspace_eq]
      rcases hx with hx|hx <;> omega
    have h:=hUMemory x h1 h2
    change u.memory x=s.memory x
    simpa only [a,prepared_memory] using h
  · intro r hr hne
    change (Function.update u.indices 32004 (u.indices 32004+1)) r=s.indices r
    rw [Function.update_of_ne hne]
    exact (hUIndices r hr).trans (square_setup_index_frame radix g r hr)
  · intro r hr
    change u.registers r=s.registers r
    simpa only [a,prepared_reals] using hUReals r hr

end NLADyadicRecoveryPowerRound
end
