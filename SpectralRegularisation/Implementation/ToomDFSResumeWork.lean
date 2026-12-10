module

/- Actual parent-address reconstruction, child-product copy and shared rank increment. -/
public import SpectralRegularisation.Implementation.ToomDFSReturnWork

@[expose] public section

noncomputable section
namespace NLAToomDFSResume
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAToomDFSController NLAToomDFSCall
open NLAToomDFSChildCopy NLAToomNodeLayout

theorem address_values (s : MachineState) :
    (run addressAssignments s).indices 73 = s.indices 1001+16*s.indices 64 := by
  simp [addressAssignments,layoutAssignments,run,applyAssignment,destination,value,Nat.mul_comm]

theorem address_frame (s : MachineState) (r : ℕ)
    (hr : r ∉ [60,61,62,63,70,71,72,73,74,75]) :
    (run addressAssignments s).indices r = s.indices r := by
  apply run_index_outside
  have hDest : ∀ a ∈ addressAssignments,
      destination a ∈ [60,61,62,63,70,71,72,73,74,75] := by
    simp [addressAssignments,layoutAssignments,destination]
  intro a ha heq
  exact hr (heq ▸ hDest a ha)

theorem address_execution (k : ℕ) (s : MachineState) (hpc : s.pc = address k 19) :
    execute (controller k) 21 s =
      some (callResult k 19 20 (run addressAssignments {s with pc := 0})) := by
  obtain ⟨he,hh,hp⟩ := program_correct addressAssignments {s with pc := 0} rfl
  exact execute_call k 19 20 (program addressAssignments) (by decide) rfl s _ hpc 20 he hh

theorem productCopy_values (s : MachineState) :
    (run productCopyAssignments s).indices 0 = 2*(2*s.indices 66-s.indices 116) ∧
    (run productCopyAssignments s).indices 15 = s.indices 1003 ∧
    (run productCopyAssignments s).indices 16 =
      s.indices 73+2*(2*s.indices 66-s.indices 116)*s.indices 65 := by
  simp [run,productCopyAssignments,applyAssignment,destination,value,Nat.mul_comm]

theorem productCopy_index_frame (s : MachineState) (r : ℕ) (hr : 64 ≤ r) :
    (run productCopyAssignments s).indices r = s.indices r := by
  apply run_index_outside
  simp [productCopyAssignments,destination]
  omega

theorem productCopy_execution (k : ℕ) (s : MachineState) (hpc : s.pc = address k 20) :
    ∃ final, execute (controller k) 9 s = some final ∧ final.pc = address k 21 ∧
      final.indices 0 = 2*(2*s.indices 66-s.indices 116) ∧
      final.indices 15 = s.indices 1003 ∧
      final.indices 16 = s.indices 73+2*(2*s.indices 66-s.indices 116)*s.indices 65 ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ r, 64 ≤ r → final.indices r = s.indices r) := by
  let source : MachineState := {s with pc := 0}
  let data := run productCopyAssignments source
  obtain ⟨he,hh,hp⟩ := program_correct productCopyAssignments source rfl
  let final := callResult k 20 21 data
  obtain ⟨h0,h15,h16⟩ := productCopy_values source
  have hTrace := execute_call k 20 21 (program productCopyAssignments) (by decide) rfl
    s data hpc 8 he hh
  refine ⟨final,hTrace,rfl,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [final,callResult,jumpState,relocateState]
    exact h0
  · dsimp only [final,callResult,jumpState,relocateState]
    exact h15
  · dsimp only [final,callResult,jumpState,relocateState]
    exact h16
  · dsimp only [final,callResult,jumpState,relocateState]
    rw [run_memory]
  · dsimp only [final,callResult,jumpState,relocateState]
    rw [run_reals]
  · intro r hr
    dsimp only [final,callResult,jumpState,relocateState]
    exact productCopy_index_frame source r hr

theorem increment_execution (k : ℕ) (s : MachineState) (hpc : s.pc = address k 22) :
    ∃ final, execute (controller k) 2 s = some final ∧ final.pc = address k 5 ∧
      final.indices 65 = s.indices 65+s.indices 116 ∧
      (∀ r, r ≠ 65 → final.indices r = s.indices r) ∧
      final.memory = s.memory ∧ final.registers = s.registers := by
  let source : MachineState := {s with pc := 0}
  let data := run [.add 65 65 116] source
  obtain ⟨he,hh,hp⟩ := program_correct [.add 65 65 116] source rfl
  let final := callResult k 22 5 data
  refine ⟨final,execute_call k 22 5 (program [.add 65 65 116]) (by decide) rfl
    s data hpc 1 he hh,rfl,?_,?_,run_memory _ _,run_reals _ _⟩
  · simp [final,callResult,jumpState,relocateState,data,run,applyAssignment,destination,value,source]
  · intro r hr
    exact run_index_outside [.add 65 65 116] source r (by simpa [destination] using hr)

/-- The actual returned product is copied into the current rank's slot before
    that rank is incremented and control returns to the one shared guard. -/
theorem child_product_execution (k n rank d base childOut : ℕ) (s : MachineState)
    (hd : 1 ≤ d) (hpc : s.pc = address k 19) (hN : s.indices 64 = n)
    (hRank : s.indices 65 = rank) (hD : s.indices 66 = d)
    (hBase : s.indices 1001 = base) (hOut : s.indices 1003 = childOut)
    (hOne : s.indices 116 = 1)
    (hSeparate : base+16*n+2*(2*d-1)*rank+2*(2*d-1) ≤ childOut ∨
      childOut+2*(2*d-1) ≤ base+16*n+2*(2*d-1)*rank) :
    ∃ steps final, execute (controller k) steps s = some final ∧ final.pc = address k 5 ∧
      final.indices 65 = rank+1 ∧
      (∀ i < 2*(2*d-1), final.memory (base+16*n+2*(2*d-1)*rank+i) =
        s.memory (childOut+i)) ∧
      (∀ a, a < base+16*n+2*(2*d-1)*rank ∨
        base+16*n+2*(2*d-1)*rank+2*(2*d-1) ≤ a → final.memory a = s.memory a) ∧
      (∀ r, 64 ≤ r → r ≠ 65 → final.indices r =
        (run addressAssignments {s with pc := 0}).indices r) ∧
      (∀ r, 9 ≤ r → final.registers r = s.registers r) ∧ steps ≤ 24*d+27 := by
  let source : MachineState := {s with pc := 0}
  let rebuilt := callResult k 19 20 (run addressAssignments source)
  have heRebuilt : execute (controller k) 21 s = some rebuilt := address_execution k s hpc
  have rebuiltIndex (r : ℕ) (hr : r ∉ [60,61,62,63,70,71,72,73,74,75]) :
      rebuilt.indices r = s.indices r := address_frame source r hr
  have hmRebuilt : rebuilt.memory = s.memory := by
    dsimp only [rebuilt,callResult,jumpState,relocateState]
    rw [run_memory]
  have hrRebuilt : rebuilt.registers = s.registers := by
    dsimp only [rebuilt,callResult,jumpState,relocateState]
    rw [run_reals]
  have hProducts : rebuilt.indices 73 = base+16*n := by
    change (run addressAssignments source).indices 73 = _
    rw [address_values]
    change s.indices 1001+16*s.indices 64 = _
    rw [hBase,hN]
  have hDRebuilt : rebuilt.indices 66 = d := (rebuiltIndex 66 (by decide)).trans hD
  have hRankRebuilt : rebuilt.indices 65 = rank := (rebuiltIndex 65 (by decide)).trans hRank
  have hOneRebuilt : rebuilt.indices 116 = 1 := (rebuiltIndex 116 (by decide)).trans hOne
  have hOutRebuilt : rebuilt.indices 1003 = childOut := (rebuiltIndex 1003 (by decide)).trans hOut
  obtain ⟨prepared,hePrep,hpPrep,hCount,hSource,hDestination,hmPrep,hrPrep,hiPrep⟩ :=
    productCopy_execution k rebuilt rfl
  have hCount' : prepared.indices 0 = 2*(2*d-1) := by rw [hCount,hDRebuilt,hOneRebuilt]
  have hSource' : prepared.indices 15 = childOut := hSource.trans hOutRebuilt
  have hDestination' : prepared.indices 16 = base+16*n+2*(2*d-1)*rank := by
    rw [hDestination,hProducts,hDRebuilt,hOneRebuilt,hRankRebuilt]
  obtain ⟨tc,copied,heCopy,hpCopy,hwCopy,hfCopy,hiCopy,hrCopy,htCopy⟩ :=
    copy_execution k 21 22 (2*(2*d-1)) childOut (base+16*n+2*(2*d-1)*rank)
      (by decide) rfl prepared hpPrep hCount' hSource' hDestination' hSeparate
  have copiedIndex (r : ℕ) (hr : 64 ≤ r) : copied.indices r = rebuilt.indices r :=
    (hiCopy r (by omega)).trans (hiPrep r hr)
  obtain ⟨final,heInc,hpInc,hRankInc,hiInc,hmInc,hrInc⟩ := increment_execution k copied hpCopy
  have hTrace : execute (controller k) (21+9+tc+2) s = some final := by
    rw [execute_add,execute_add,execute_add,heRebuilt,Option.bind_some,hePrep,
      Option.bind_some,heCopy,Option.bind_some,heInc]
  refine ⟨21+9+tc+2,final,hTrace,hpInc,?_,?_,?_,?_,?_,by omega⟩
  · rw [hRankInc,copiedIndex 65 (by decide),copiedIndex 116 (by decide),hRankRebuilt,hOneRebuilt]
  · intro i hi
    rw [congrFun hmInc _,hwCopy i hi,congrFun hmPrep _,congrFun hmRebuilt _]
  · intro a ha
    rw [congrFun hmInc a,hfCopy a ha,congrFun hmPrep a,congrFun hmRebuilt a]
  · intro r hr hne
    have hRel := (hiInc r hne).trans (copiedIndex r hr)
    simpa only [rebuilt,callResult,jumpState,relocateState] using hRel
  · intro r hr
    exact (congrFun hrInc r).trans ((hrCopy r hr).trans
      ((congrFun hrPrep r).trans (congrFun hrRebuilt r)))

end NLAToomDFSResume
