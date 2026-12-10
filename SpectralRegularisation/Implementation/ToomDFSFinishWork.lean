module

/- Actual rank-loop exit and interpolation in the fixed DFS controller. -/
public import SpectralRegularisation.Implementation.ToomDFSResumeWork

@[expose] public section

noncomputable section
namespace NLAToomDFSFinish
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAToomDFSController NLAToomDFSCall
open NLAToomInterpolationProgram NLAToomWeightedAccumulate NLAFixedArityToom

theorem rank_guard_fetch (k : ℕ) (s : MachineState) (hpc : s.pc = address k 5) :
    (controller k)[s.pc]? = some (.indexBranchLT 65 119 (address k 6) (address k 23)) := by
  rw [hpc,controller_split k 5 (by decide),←beforeBlocks_length k 5 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks k 5) (afterBlocks k 5)
      (.indexBranchLT 65 119 (address k 6) (address k 23))

theorem interpolation_values (s : MachineState) :
    (run interpolationAssignments s).indices 12 = s.indices 66 ∧
    (run interpolationAssignments s).indices 34 = s.indices 73 ∧
    (run interpolationAssignments s).indices 36 = s.indices 70 := by
  simp [run,interpolationAssignments,applyAssignment,destination,value]

theorem interpolation_index_frame (s : MachineState) (r : ℕ) (hr : 64 ≤ r) :
    (run interpolationAssignments s).indices r = s.indices r := by
  apply run_index_outside
  simp [interpolationAssignments,destination]
  omega

/-- Every product table is an ordinary input here; its recursive production is
    established separately by the shared rank/level execution induction. -/
theorem finish_execution (k d products output : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (q : Fin (2*k-1) → Polynomial ℂ) (s : MachineState) (hpc : s.pc = address k 5)
    (hRank : s.indices 65 = nodeCount k) (hLimit : s.indices 119 = nodeCount k)
    (hD : s.indices 66 = d) (hProducts : s.indices 73 = products)
    (hOutput : s.indices 70 = output)
    (hDegree : ∀ j, (q j).degree < productCount d)
    (hInput : ∀ j : Fin (2*k-1), ∀ t < productCount d,
      complexWord s.memory (products+2*productCount d*j.val) t = (q j).coeff t)
    (hSeparate : output+2*outputCount k d ≤ products ∨
      products+2*productCount d*(2*k-1) ≤ output) :
    ∃ steps final, execute (controller k) steps s = some final ∧ final.pc = address k 14 ∧
      (∀ t < outputCount k d, complexWord final.memory output t = (combineProducts k d q).coeff t) ∧
      (∀ a, a < output ∨ output+2*outputCount k d ≤ a → final.memory a = s.memory a) ∧
      (∀ r, 64 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 10 ≤ r → final.registers r = s.registers r) ∧
      steps ≤ (16*k+60*((2*k-1)*(2*k-1))+26)*d := by
  let entered : MachineState := {s with pc := address k 23}
  have hGuard : execute (controller k) 1 s = some entered := by
    have hFetch := rank_guard_fetch k s hpc
    simp [execute,step,hFetch,hRank,hLimit,entered]
  let sourceP : MachineState := {entered with pc := 0}
  let preparedData := run interpolationAssignments sourceP
  obtain ⟨heP,hhP,hpP⟩ := program_correct interpolationAssignments sourceP rfl
  let prepared := callResult k 23 24 preparedData
  have hePrep : execute (controller k) 5 entered = some prepared :=
    execute_call k 23 24 (program interpolationAssignments) (by decide) rfl entered preparedData rfl 4 heP hhP
  obtain ⟨hDPrep,hProductsPrep,hOutputPrep⟩ := interpolation_values sourceP
  have hmPrep : prepared.memory = s.memory := by
    dsimp only [prepared,callResult,jumpState,relocateState]
    rw [run_memory]
  have hrPrep : prepared.registers = s.registers := by
    dsimp only [prepared,callResult,jumpState,relocateState]
    rw [run_reals]
  let sourceI : MachineState := {prepared with pc := 0}
  have hD' : sourceI.indices 12 = d := hDPrep.trans hD
  have hProducts' : sourceI.indices 34 = products := hProductsPrep.trans hProducts
  have hOutput' : sourceI.indices 36 = output := hOutputPrep.trans hOutput
  obtain ⟨ti,interpolated,heI,hhI,hpI,hwI,hInputI,hfI,hiI,hrI,htI⟩ :=
    interpolationProgram_correct k d products output hk hd q sourceI rfl hD' hProducts' hOutput'
      hDegree (by intro j t ht; change complexWord prepared.memory _ _ = _; rw [hmPrep]; exact hInput j t ht)
      hSeparate
  let final := callResult k 24 14 interpolated
  have heInterp : execute (controller k) (ti+1) prepared = some final :=
    execute_call k 24 14 (interpolationProgram k) (by decide) rfl prepared interpolated rfl ti heI hhI
  have hTrace : execute (controller k) (1+5+(ti+1)) s = some final := by
    rw [execute_add,execute_add,hGuard,Option.bind_some,hePrep,Option.bind_some,heInterp]
  have hOutputCost : 8*outputCount k d ≤ 16*k*d := by
    unfold outputCount
    calc
      8*(2*(k*d)-1) ≤ 8*(2*(k*d)) := Nat.mul_le_mul_left 8 (Nat.sub_le _ _)
      _ = 16*k*d := by ring
  have hProductCost : 22*productCount d+16 ≤ 60*d := by unfold productCount;omega
  have hWeighted := Nat.mul_le_mul_left ((2*k-1)*(2*k-1)) hProductCost
  refine ⟨1+5+(ti+1),final,hTrace,rfl,hwI,?_,?_,?_,by nlinarith⟩
  · intro a ha
    exact (hfI a ha).trans (congrFun hmPrep a)
  · intro r hr
    exact (hiI r (by omega)).trans (interpolation_index_frame sourceP r hr)
  · intro r hr
    exact (hrI r hr).trans (congrFun hrPrep r)

end NLAToomDFSFinish
