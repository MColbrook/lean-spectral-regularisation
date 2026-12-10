module

/- Actual complete internal-node preparation in the fixed DFS controller.
   Recursive child products and returns remain separate. -/
public import SpectralRegularisation.Implementation.ToomDFSInternalControlWork

@[expose] public section

noncomputable section
namespace NLAToomDFSEvaluation
open DeterministicSpectralRegularisation NLAToomDFSController NLAToomDFSCall
open NLAToomPreparedEvaluation NLAToomStridedGather NLAFixedArityToom

theorem evaluation_execution (k d base : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (p q : Polynomial ℂ) (s : MachineState) (hpc : s.pc = 0)
    (hN : s.indices 64 = k*d) (hBase : s.indices 1001 = base)
    (hP : ∀ i < k*d, complexWord s.memory base i = p.coeff i)
    (hQ : ∀ i < k*d, complexWord s.memory (base+2*(k*d)) i = q.coeff i) :
    ∃ steps final, execute (controller k) steps s = some final ∧ final.pc = address k 5 ∧
      final.indices 64 = k*d ∧ final.indices 66 = d ∧ final.indices 65 = 0 ∧
      final.indices 1001 = base ∧
      final.indices 116 = 1 ∧ final.indices 117 = 2 ∧ final.indices 119 = nodeCount k ∧
      (∀ j < 2*k-1, ∀ t < d, complexWord final.memory (base+8*(k*d)+2*d*j) t =
        (blockEvaluation (j : ℂ) (fun a : Fin k => chunk p d a.val)).coeff t) ∧
      (∀ j < 2*k-1, ∀ t < d, complexWord final.memory (base+12*(k*d)+2*d*j) t =
        (blockEvaluation (j : ℂ) (fun a : Fin k => chunk q d a.val)).coeff t) ∧
      (∀ a, a < base+8*(k*d) ∨ base+26*(k*d) ≤ a → final.memory a = s.memory a) ∧
      (∀ r, 120 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 10 ≤ r → final.registers r = s.registers r) ∧
      steps ≤ 3*d+48+2*((2*k-1)*(d*(25*k+26)+13)) := by
  let n := k*d
  let N := 2*k-1
  have hdn : d ≤ n := by dsimp [n]; nlinarith
  have hkn : k ≤ n := by dsimp [n]; nlinarith
  have hnPos : 1 ≤ n := by dsimp [n]; nlinarith
  have hSpan : 2*d*N ≤ 4*n := by
    dsimp [N,n]
    nlinarith [Nat.sub_le (2*k) 1]
  obtain ⟨ready,heReady,hpcReady,hReadyN,hReadyD,hReadyStage,hReadyB,hReadyOut,
      hReadyLeft,hReadyRight,hReadyProducts,hReadyTemp,hReadyChild,hmReady,hvReady,hiReady⟩ :=
    NLAToomDFSInternalSetup.internal_setup_execution k d base hk hd s hpc hN hBase
  have hReadyBase : ready.indices 1001 = base := (hiReady 1001 (by decide)).trans hBase
  obtain ⟨controlReady,heControl,hReadyOne,hReadyTwo,hReadyCount⟩ :=
    NLAToomDFSInternalControl.internal_control_execution k d hk hd s hpc hN
  have hControlEq : controlReady = ready := Option.some.inj (heControl.symm.trans heReady)
  subst controlReady
  let leftSource : MachineState := {ready with pc := 0}
  obtain ⟨tLeft,leftResult,heLeft,hhLeft,hpLeft,hwLeft,hInputLeft,hFrameLeft,hIdxLeft,hRealLeft,hTimeLeft⟩ :=
    preparedEvaluationProgram_correct k d false p base (base+24*n) (base+8*n) leftSource rfl
      hReadyD hReadyBase hReadyTemp hReadyLeft
      (by change ∀ i < k*d, complexWord ready.memory base i = p.coeff i; rw [hmReady]; exact hP)
      (Or.inr (by change base+2*(n+d) ≤ base+24*n; omega))
      (Or.inr (by change base+2*n ≤ base+8*n; omega))
      (Or.inl (by change base+8*n+2*d*N ≤ base+24*n; omega))
  let left := callResult k 3 4 leftResult
  have heLeftCall : execute (controller k) (tLeft+1) ready = some left :=
    execute_call k 3 4 (preparedEvaluationProgram k false) (by decide) rfl
      ready leftResult hpcReady tLeft heLeft hhLeft
  have leftIndex (r : ℕ) (hr : 38 ≤ r) : left.indices r = ready.indices r := hIdxLeft r hr
  have hInputQ : ∀ i < k*d, complexWord left.memory (base+2*n) i = q.coeff i := by
    intro i hi
    have hRe : left.memory (base+2*n+2*i) = s.memory (base+2*n+2*i) :=
      (hFrameLeft _ (Or.inl (by change i < n at hi; omega)) (Or.inl (by change i < n at hi; omega))).trans
        (congrFun hmReady _)
    have hIm : left.memory (base+2*n+2*i+1) = s.memory (base+2*n+2*i+1) :=
      (hFrameLeft _ (Or.inl (by change i < n at hi; omega)) (Or.inl (by change i < n at hi; omega))).trans
        (congrFun hmReady _)
    have hWord : complexWord left.memory (base+2*n) i = complexWord s.memory (base+2*n) i := by
      apply Complex.ext <;> dsimp [complexWord] <;> assumption
    exact hWord.trans (hQ i hi)
  let rightSource : MachineState := {left with pc := 0}
  obtain ⟨tRight,rightResult,heRight,hhRight,hpRight,hwRight,hInputRight,hFrameRight,hIdxRight,hRealRight,hTimeRight⟩ :=
    preparedEvaluationProgram_correct k d true q (base+2*n) (base+24*n) (base+12*n) rightSource rfl
      ((leftIndex 66 (by decide)).trans hReadyD)
      ((leftIndex 62 (by decide)).trans hReadyB)
      ((leftIndex 74 (by decide)).trans hReadyTemp)
      ((leftIndex 72 (by decide)).trans hReadyRight) hInputQ
      (Or.inr (by change base+2*n+2*(n+d) ≤ base+24*n; omega))
      (Or.inr (by change base+2*n+2*n ≤ base+12*n; omega))
      (Or.inl (by change base+12*n+2*d*N ≤ base+24*n; omega))
  let final := callResult k 4 5 rightResult
  have heRightCall : execute (controller k) (tRight+1) left = some final :=
    execute_call k 4 5 (preparedEvaluationProgram k true) (by decide) rfl
      left rightResult rfl tRight heRight hhRight
  have finalIndex (r : ℕ) (hr : 38 ≤ r) : final.indices r = ready.indices r :=
    (hIdxRight r hr).trans (leftIndex r hr)
  have hTrace : execute (controller k) ((3*d+32)+(tLeft+1)+(tRight+1)) s = some final := by
    rw [execute_add,execute_add,heReady,Option.bind_some,heLeftCall,Option.bind_some,heRightCall]
  refine ⟨(3*d+32)+(tLeft+1)+(tRight+1),final,hTrace,rfl,
    (finalIndex 64 (by decide)).trans hReadyN,(finalIndex 66 (by decide)).trans hReadyD,
    (finalIndex 65 (by decide)).trans hReadyStage,(finalIndex 1001 (by decide)).trans hReadyBase,
    (finalIndex 116 (by decide)).trans hReadyOne,(finalIndex 117 (by decide)).trans hReadyTwo,
    (finalIndex 119 (by decide)).trans hReadyCount,
    ?_,hwRight,?_,?_,?_,?_⟩
  · intro j hj t ht
    have hBlock : 2*d*j+2*d ≤ 2*d*N := by
      have h := Nat.mul_le_mul_left (2*d) (show j+1 ≤ N by omega)
      simpa only [Nat.mul_add,Nat.mul_one] using h
    have hRe : final.memory (base+8*n+2*d*j+2*t) = left.memory (base+8*n+2*d*j+2*t) :=
      hFrameRight _ (Or.inl (by omega)) (Or.inl (by omega))
    have hIm : final.memory (base+8*n+2*d*j+2*t+1) = left.memory (base+8*n+2*d*j+2*t+1) :=
      hFrameRight _ (Or.inl (by omega)) (Or.inl (by omega))
    have hWord : complexWord final.memory (base+8*n+2*d*j) t = complexWord left.memory (base+8*n+2*d*j) t := by
      apply Complex.ext <;> dsimp [complexWord] <;> assumption
    exact hWord.trans (hwLeft j hj t ht)
  · intro a ha
    have hT : a < base+24*n ∨ base+24*n+2*k ≤ a := by omega
    have hL : a < base+8*n ∨ base+8*n+2*d*N ≤ a := by omega
    have hR : a < base+12*n ∨ base+12*n+2*d*N ≤ a := by omega
    exact (hFrameRight a hT hR).trans ((hFrameLeft a hT hL).trans (congrFun hmReady a))
  · intro r hr
    exact (finalIndex r (by omega)).trans (hiReady r hr)
  · intro r hr
    exact (hRealRight r hr).trans ((hRealLeft r hr).trans (congrFun hvReady r))
  · omega

end NLAToomDFSEvaluation
