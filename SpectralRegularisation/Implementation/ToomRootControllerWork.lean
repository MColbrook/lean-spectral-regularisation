module

/- Actual root call of the same fully recursive Toom controller. -/
public import SpectralRegularisation.Implementation.ToomRootSetupWork

@[expose] public section

noncomputable section
namespace NLAToomRootController
open DeterministicSpectralRegularisation NLAToomRootProgram NLAToomDFSInvariant NLAToomDFSLevel
open NLAToomStridedGather

theorem controller_execution (k level base : ℕ) (hk : 2 ≤ k) (p q : Polynomial ℂ)
    (hp : p.degree < ((k^level : ℕ) : WithBot ℕ)) (hq : q.degree < ((k^level : ℕ) : WithBot ℕ))
    (s : MachineState) (hpc : s.pc = address k 7) (hN : s.indices 64 = k^level)
    (hBase : s.indices 1001 = base) (hStack : s.indices 1000 = base+64*(k^level))
    (hDepth : s.indices 1002 = 0)
    (hP : ∀ i < k^level, complexWord s.memory base i = p.coeff i)
    (hQ : ∀ i < k^level, complexWord s.memory (base+2*(k^level)) i = q.coeff i) :
    ∃ steps final, execute (rootProgram k) steps s = some final ∧ final.pc = address k 8 ∧
      final.indices 64 = k^level ∧
      (∀ i < 2*(k^level)-1, complexWord final.memory (base+4*(k^level)) i = (p*q).coeff i) ∧
      (∀ a, a < base ∨ base+67*(k^level) ≤ a → final.memory a = s.memory a) ∧
      (∀ r, 1004 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) ∧
      steps ≤ subtreeClock k level+2 := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨t,result,he,hpcResult,hNResult,hBaseResult,hStackResult,hDepthResult,hOneResult,hLimitResult,
      hw,hf,hi,hr,ht⟩ :=
    subtree_all k hk level p q base (base+64*(k^level)) 0 source
      (by simpa only [Nat.cast_pow] using hp) (by simpa only [Nat.cast_pow] using hq)
      (by omega) rfl hN hBase hStack hDepth hP hQ
  obtain ⟨hExit,hHalt⟩ := NLAToomDFSReturn.root_exit k result hpcResult hDepthResult hOneResult
  let halted : MachineState := {result with pc := NLAToomDFSController.address k 27}
  have hWhole : execute (NLAToomDFSController.controller k) (t+1) source = some halted := by
    rw [execute_add,he,Option.bind_some]
    exact hExit
  have hIndexFrame := NLAToomDFSIndexFrame.execute_preserves_wrapper_context k (t+1) source halted hWhole
  let final := callResult k 7 8 halted
  have hRun : execute (rootProgram k) (t+1+1) s = some final :=
    execute_call k 7 8 (NLAToomDFSController.controller k) (by decide) rfl s halted hpc (t+1) hWhole hHalt
  have hLevel := NLAToomRadixCapacity.level_le_size k level hk
  refine ⟨t+1+1,final,hRun,rfl,?_,?_,?_,?_,?_,by omega⟩
  · dsimp only [final,callResult,NLAToomDFSController.jumpState,relocateState,halted]
    exact hNResult
  · dsimp only [final,callResult,NLAToomDFSController.jumpState,relocateState,halted]
    exact hw
  · intro a ha
    dsimp only [final,callResult,NLAToomDFSController.jumpState,relocateState,halted]
    apply hf a <;> omega
  · intro r hr
    dsimp only [final,callResult,NLAToomDFSController.jumpState,relocateState]
    exact hIndexFrame r hr
  · intro r hR
    dsimp only [final,callResult,NLAToomDFSController.jumpState,relocateState,halted]
    exact hr r hR

end NLAToomRootController
