module

/- Level induction for the one fixed shared-call-site polynomial controller. -/
public import SpectralRegularisation.Implementation.ToomDFSLoopWork

@[expose] public section

noncomputable section
namespace NLAToomDFSLevel
open DeterministicSpectralRegularisation NLAToomDFSController NLAToomStridedGather
open NLAToomDFSInvariant NLAToomDFSRankStep NLAToomDFSLoop NLAFixedArityToom

def nodeOverhead (k : ℕ) : ℕ :=
  77+2*nodeCount k*(25*k+39)+233*nodeCount k+16*k+60*(nodeCount k*nodeCount k)

def subtreeClock (k : ℕ) : ℕ → ℕ
  | 0 => 29
  | level+1 => nodeCount k*subtreeClock k level+nodeOverhead k*(k^(level+1))

theorem subtree_succ (k level childClock : ℕ) (hk : 2 ≤ k)
    (hChild : SubtreeRuns k level childClock) :
    SubtreeRuns k (level+1) (nodeCount k*childClock+nodeOverhead k*(k^(level+1))) := by
  intro p q base stack depth s hp hq hSpace hpc hN hBase hStack hDepth hP hQ
  let d := k^level
  let n := k*d
  let N := nodeCount k
  have hPower : k^(level+1) = n := by dsimp [n,d];rw [pow_succ];ring
  have hd : 1 ≤ d := by
    dsimp [d]
    have hPow := pow_pos (by omega : 0 < k) level
    omega
  have hdn : d ≤ n := by dsimp [n];nlinarith only [hk,hd]
  have hn : 1 ≤ n := by omega
  have hpN : p.degree < (n : ℕ) := by simpa only [←hPower,Nat.cast_pow] using hp
  have hqN : q.degree < (n : ℕ) := by simpa only [←hPower,Nat.cast_pow] using hq
  rw [hPower] at hSpace hN hP hQ ⊢
  obtain ⟨te,ready,heE,hpE,hNE,hDE,hRankE,hBaseE,hOutE,hLeftE,hRightE,hProductsE,hTempE,hChildE,
    hOneE,hTwoE,hLimitE,hwAE,hwBE,hfE,hiE,hrE,htE⟩ :=
    NLAToomDFSControlRefinement.evaluation_execution_framed k d base hk hd p q s hpc hN hBase hP hQ
  let a : Fin (2*k-1) → Polynomial ℂ := fun j =>
    blockEvaluation (integerNode j) (fun i : Fin k => chunk p d i.val)
  let b : Fin (2*k-1) → Polynomial ℂ := fun j =>
    blockEvaluation (integerNode j) (fun i : Fin k => chunk q d i.val)
  have ha : ∀ j, (a j).degree < k^level := by
    intro j
    simpa only [d,Nat.cast_pow] using
      blockEvaluation_degree_lt (integerNode j) (fun i : Fin k => chunk p d i.val) d
        (fun i => chunk_degree_lt p d i.val)
  have hb : ∀ j, (b j).degree < k^level := by
    intro j
    simpa only [d,Nat.cast_pow] using
      blockEvaluation_degree_lt (integerNode j) (fun i : Fin k => chunk q d i.val) d
        (fun i => chunk_degree_lt q d i.val)
  have hCtx : NodeContext k n d 0 base stack depth ready := {
    hpc := hpE
    hN := hNE
    hD := hDE
    hRank := hRankE
    hBase := hBaseE
    hStack := (hiE 1000 (by decide)).trans hStack
    hDepth := (hiE 1002 (by decide)).trans hDepth
    hOne := hOneE
    hLimit := hLimitE
    hOutput := hOutE
    hLeft := hLeftE
    hRight := hRightE
    hProducts := hProductsE
    hChild := hChildE }
  obtain ⟨tl,middle,heL,hCtxL,hwL,hfL,hiL,hrL,htL⟩ :=
    ranks_execution k level childClock n base stack depth hk rfl hSpace hChild a b ha hb N 0 (by simp [N])
      ready hCtx (by intro j i hi;exact hwAE j.val j.isLt i hi)
      (by intro j i hi;exact hwBE j.val j.isLt i hi) (by intro j hj;omega)
  have hSpan : 2*NLAToomInterpolationProgram.outputCount k d ≤ 4*n := by
    change 2*(2*n-1) ≤ 4*n
    omega
  obtain ⟨tf,final,heF,hpF,hwF,hfF,hiF,hrF,htF⟩ :=
    NLAToomDFSFinish.finish_execution k d (base+16*n) (base+4*n) (by omega) hd
      (fun j => a j*b j) middle hCtxL.hpc hCtxL.hRank hCtxL.hLimit hCtxL.hD hCtxL.hProducts hCtxL.hOutput
      (by intro j;exact NLAToomCoefficientSemantics.chunk_point_product_degree p q k d (integerNode j) hd)
      hwL (Or.inl (by omega))
  have hCombined : combineProducts k d (fun j => a j*b j) = p*q := by
    change combineProducts k d (fun j =>
      blockEvaluation (integerNode j) (fun i : Fin k => chunk p d i.val)*
      blockEvaluation (integerNode j) (fun i : Fin k => chunk q d i.val)) = _
    rw [combineProducts_exact (by omega : 1 ≤ k) d,
      join_chunks p k d hpN,join_chunks q k d hqN]
  have hTrace : execute (controller k) (te+tl+tf) s = some final := by
    rw [execute_add,execute_add,heE,Option.bind_some,heL,Option.bind_some,heF]
  have hEvalFrame : ArenaFrame base n stack (level+1) s.memory ready.memory := by
    intro x hx hs
    apply hfE x
    change x < base+8*n ∨ base+26*n ≤ x
    omega
  have hFinishFrame : ArenaFrame base n stack (level+1) middle.memory final.memory := by
    intro x hx hs
    apply hfF x
    omega
  have hEvalBase : 3*d+48 ≤ 51*n := by omega
  have hEvalTerms : d*(25*k+26)+13 ≤ n*(25*k+39) := by
    have hMul := Nat.mul_le_mul_right (25*k+26) hdn
    nlinarith only [hMul,hn]
  have hEvalWeighted := Nat.mul_le_mul_left (2*N) hEvalTerms
  have hEvalClock : te ≤ (51+2*N*(25*k+39))*n := by
    change te ≤ 3*d+48+2*(N*(d*(25*k+26)+13)) at htE
    nlinarith only [htE,hEvalBase,hEvalWeighted]
  have hFinishWeighted := Nat.mul_le_mul_left (16*k+60*(N*N)+26) hdn
  have hFinishClock : tf ≤ (16*k+60*(N*N)+26)*n := by
    exact htF.trans hFinishWeighted
  refine ⟨te+tl+tf,final,hTrace,hpF,(hiF 64 (by decide)).trans hCtxL.hN,
    (hiF 1001 (by decide)).trans hCtxL.hBase,(hiF 1000 (by decide)).trans hCtxL.hStack,
    (hiF 1002 (by decide)).trans hCtxL.hDepth,(hiF 116 (by decide)).trans hCtxL.hOne,
    (hiF 119 (by decide)).trans hCtxL.hLimit,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [hCombined] at hwF
    exact hwF i hi
  · exact ArenaFrame.trans _ _ _ _ _ _ _
      (ArenaFrame.trans _ _ _ _ _ _ _ hEvalFrame hfL) hFinishFrame
  · intro r hr
    exact (hiF r (by omega)).trans ((hiL r hr).trans (hiE r (by omega)))
  · intro r hr
    exact (hrF r (by omega)).trans ((hrL r hr).trans (hrE r (by omega)))
  · change te+tl+tf ≤ N*childClock+nodeOverhead k*n
    unfold nodeOverhead
    change tl ≤ N*(childClock+233*n) at htL
    nlinarith only [hEvalClock,hFinishClock,htL]

theorem subtree_all (k : ℕ) (hk : 2 ≤ k) (level : ℕ) :
    SubtreeRuns k level (subtreeClock k level) := by
  induction level with
  | zero => exact subtree_zero k
  | succ level ih => exact subtree_succ k level (subtreeClock k level) hk ih

theorem subtreeClock_le_linearRecurrence (k level : ℕ) (hk : 2 ≤ k) :
    subtreeClock k level ≤ 29*linearRecurrence k (nodeOverhead k) level := by
  have hN : nodeCount k = k+(k-1) := by unfold nodeCount;omega
  induction level with
  | zero => simp [subtreeClock,linearRecurrence]
  | succ level ih =>
    simp only [subtreeClock,linearRecurrence,←hN]
    calc
      nodeCount k*subtreeClock k level+nodeOverhead k*k^(level+1) ≤
          nodeCount k*(29*linearRecurrence k (nodeOverhead k) level)+
            29*(nodeOverhead k*k^(level+1)) :=
        Nat.add_le_add (Nat.mul_le_mul_left (nodeCount k) ih) (by omega)
      _ = _ := by ring

theorem subtreeClock_le_leaf_count (k level : ℕ) (hk : 2 ≤ k) :
    subtreeClock k level ≤ 29*(nodeOverhead k*k+1)*(2*k-1)^level := by
  calc
    _ ≤ 29*linearRecurrence k (nodeOverhead k) level := subtreeClock_le_linearRecurrence k level hk
    _ ≤ 29*((nodeOverhead k*k+1)*(2*k-1)^level) :=
      Nat.mul_le_mul_left 29 (linearRecurrence_bound k (nodeOverhead k) level hk)
    _ = _ := by ring

/-- Integer-powered form of the actual subtree clock's exponent1+1/M.
    M fixes the source radix; it is not a runtime or code-generation input. -/
theorem fixed_radix_clock_power_bound (M level : ℕ) (hM : 0 < M) :
    (subtreeClock (2^M) level)^M ≤
      (29*(nodeOverhead (2^M)*(2^M)+1))^M*((2^M)^level)^(M+1) := by
  have hPred : 1 ≤ (2 : ℕ)^(M-1) := by
    have h := pow_pos (by decide : 0 < (2 : ℕ)) (M-1)
    omega
  have hK : 2 ≤ (2 : ℕ)^M := by
    calc
      2 ≤ 2^(M-1)*2 := by omega
      _ = 2^((M-1)+1) := (pow_succ 2 (M-1)).symm
      _ = 2^M := by congr 1;omega
  have hClock := subtreeClock_le_leaf_count (2^M) level hK
  calc
    _ ≤ (29*(nodeOverhead (2^M)*(2^M)+1)*(2*(2^M)-1)^level)^M :=
      Nat.pow_le_pow_left hClock M
    _ = (29*(nodeOverhead (2^M)*(2^M)+1))^M*((2*(2^M)-1)^level)^M := by rw [mul_pow]
    _ ≤ _ := Nat.mul_le_mul_left _ (fixed_radix_leaf_power_bound M level)

end NLAToomDFSLevel
