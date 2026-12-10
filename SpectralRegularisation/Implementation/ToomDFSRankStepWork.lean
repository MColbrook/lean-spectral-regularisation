module

/- One actual recursive rank step; the child trace is the level-induction hypothesis. -/
public import SpectralRegularisation.Implementation.ToomDFSInvariantWork

@[expose] public section

noncomputable section
namespace NLAToomDFSRankStep
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAToomDFSController NLAToomDFSCall
open NLAToomStridedGather NLAToomDFSInvariant NLAToomDFSChildCopy NLAToomDFSResume

structure NodeContext (k n d rank base stack depth : ℕ) (s : MachineState) : Prop where
  hpc : s.pc = address k 5
  hN : s.indices 64 = n
  hD : s.indices 66 = d
  hRank : s.indices 65 = rank
  hBase : s.indices 1001 = base
  hStack : s.indices 1000 = stack
  hDepth : s.indices 1002 = depth
  hOne : s.indices 116 = 1
  hLimit : s.indices 119 = nodeCount k
  hOutput : s.indices 70 = base+4*n
  hLeft : s.indices 71 = base+8*n
  hRight : s.indices 72 = base+12*n
  hProducts : s.indices 73 = base+16*n
  hChild : s.indices 75 = base+32*n

/-- One rank can write its product slot, the reused child arena, and relative
    metadata; evaluation tables and all other product slots remain framed. -/
def RankFrame (base n d rank stack level : ℕ) (old new : ℕ → ℝ) : Prop :=
  ∀ a, (a < base+16*n+2*(2*d-1)*rank ∨
    base+16*n+2*(2*d-1)*rank+2*(2*d-1) ≤ a) →
    (a < base+32*n ∨ base+32*n+64*d ≤ a) →
    (a < stack ∨ stack+3*(level+1) ≤ a) → new a = old a

theorem address_values_all (s : MachineState) :
    (run NLAToomNodeLayout.addressAssignments s).indices 70 = s.indices 1001+4*s.indices 64 ∧
    (run NLAToomNodeLayout.addressAssignments s).indices 71 = s.indices 1001+8*s.indices 64 ∧
    (run NLAToomNodeLayout.addressAssignments s).indices 72 = s.indices 1001+12*s.indices 64 ∧
    (run NLAToomNodeLayout.addressAssignments s).indices 73 = s.indices 1001+16*s.indices 64 ∧
    (run NLAToomNodeLayout.addressAssignments s).indices 75 = s.indices 1001+32*s.indices 64 := by
  simp [NLAToomNodeLayout.addressAssignments,NLAToomNodeLayout.layoutAssignments,
    run,applyAssignment,destination,value,Nat.mul_comm]
  omega

theorem RankFrame.arena (k n d rank stack level base : ℕ) (old new : ℕ → ℝ)
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hn : n = k*d) (hRank : rank < nodeCount k)
    (hf : RankFrame base n d rank stack level old new) :
    ArenaFrame base n stack (level+1) old new := by
  obtain ⟨h0,h1,h2,h3,hProducts,hTemp,hLeft,hChild⟩ :=
    NLAToomNodeLayout.node_arena_bounds k d n hk hd hn
  have hSlot : 2*(2*d-1)*rank+2*(2*d-1) ≤ 2*(2*d-1)*(2*k-1) := by
    have h := Nat.mul_le_mul_left (2*(2*d-1)) (show rank+1 ≤ 2*k-1 by simpa [nodeCount] using hRank)
    simpa only [Nat.mul_add,Nat.mul_one] using h
  have hProductCap : 2*(2*d-1)*(2*k-1) ≤ 8*n := by nlinarith
  intro a ha hs
  exact hf a (by omega) (by omega) hs

theorem node_positive (k n d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d) (hn : n = k*d) :
    1 ≤ n ∧ d ≤ n ∧ k ≤ n ∧ 32*n+64*d ≤ 64*n := by
  rw [hn]
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

theorem RankFrame.below (k n d rank stack level base : ℕ) (old new : ℕ → ℝ)
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hn : n = k*d) (hRank : rank < nodeCount k)
    (hSpace : base+64*n ≤ stack) (hf : RankFrame base n d rank stack level old new)
    (a : ℕ) (ha : a < base+16*n+2*(2*d-1)*rank) : new a = old a := by
  have hRankLe : rank ≤ 2*k-1 := by dsimp [nodeCount] at hRank;omega
  have hMul := Nat.mul_le_mul_left (2*(2*d-1)) hRankLe
  have hFull := (NLAToomNodeLayout.node_arena_bounds k d n hk hd hn).2.2.2.2.1
  have hProductCap : 2*(2*d-1)*rank ≤ 8*n := by nlinarith only [hMul,hFull]
  exact hf a (Or.inl ha) (Or.inl (by omega)) (Or.inl (by omega))

/-- This is the actual recursive call prefix plus the level-induction trace.
    The child is the same fixed controller, starting at entry0 and stopping
    before its shared return handler. No separate product program is invoked. -/
theorem child_execution (k level childClock n rank base stack depth : ℕ)
    (hk : 2 ≤ k) (hn : n = k*(k^level)) (hRank : rank < nodeCount k)
    (hSpace : base+64*n ≤ stack) (hChild : SubtreeRuns k level childClock)
    (p q : Polynomial ℂ) (hp : p.degree < k^level) (hq : q.degree < k^level)
    (s : MachineState) (hCtx : NodeContext k n (k^level) rank base stack depth s)
    (hP : ∀ i < k^level, complexWord s.memory (base+8*n+2*(k^level)*rank) i = p.coeff i)
    (hQ : ∀ i < k^level, complexWord s.memory (base+12*n+2*(k^level)*rank) i = q.coeff i) :
    ∃ steps final, execute (controller k) steps s = some final ∧ final.pc = address k 14 ∧
      final.indices 64 = k^level ∧ final.indices 1001 = base+32*n ∧
      final.indices 1000 = stack+3 ∧ final.indices 1002 = depth+1 ∧
      final.indices 116 = 1 ∧ final.indices 119 = nodeCount k ∧
      (∀ i < 2*(k^level)-1, complexWord final.memory (base+32*n+4*(k^level)) i = (p*q).coeff i) ∧
      final.memory stack = (n : ℝ) ∧ final.memory (stack+1) = (rank : ℝ) ∧
      final.memory (stack+2) = ((k^level : ℕ) : ℝ) ∧
      (∀ a, (a < base+32*n ∨ base+32*n+64*(k^level) ≤ a) →
        (a < stack ∨ stack+3*(level+1) ≤ a) → final.memory a = s.memory a) ∧
      (∀ r, 1024 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) ∧
      steps ≤ childClock+24*(k^level)+54 := by
  let d := k^level
  change n = k*d at hn
  have hd : 1 ≤ d := by
    dsimp [d]
    have hPower := pow_pos (by omega : 0 < k) level
    omega
  obtain ⟨hNPos,hDLe,hKLe,hFit⟩ := node_positive k n d hk hd hn
  have hBlock : 2*d*rank+2*d ≤ 2*d*nodeCount k := by
    have h := Nat.mul_le_mul_left (2*d) (show rank+1 ≤ nodeCount k by omega)
    simpa only [Nat.mul_add,Nat.mul_one] using h
  have hEvalSpan : 2*d*nodeCount k ≤ 4*n := by
    dsimp [nodeCount]
    nlinarith [Nat.sub_le (2*k) 1]
  obtain ⟨tc,copied,heC,hpC,hwCL,hwCR,hfC,hiC,hrC,htC⟩ :=
    child_inputs_execution k d rank (base+8*n) (base+12*n) (base+32*n) s
      hCtx.hpc hCtx.hD hCtx.hRank hCtx.hLimit hCtx.hLeft hCtx.hRight hCtx.hChild
      hRank (by omega) (by omega)
  obtain ⟨descended,heD,hpD,hND,hStackD,hBaseD,hDepthD,hwD0,hwD1,hwD2,hfD,hiD,hrD⟩ :=
    NLAToomDFSDescend.descend_execution k n rank d stack (base+32*n) depth copied hpC
      ((hiC 64 (by decide)).trans hCtx.hN) ((hiC 65 (by decide)).trans hCtx.hRank)
      ((hiC 66 (by decide)).trans hCtx.hD) ((hiC 1000 (by decide)).trans hCtx.hStack)
      ((hiC 75 (by decide)).trans hCtx.hChild) ((hiC 1002 (by decide)).trans hCtx.hDepth)
      ((hiC 116 (by decide)).trans hCtx.hOne)
  have hChildEnd : base+32*n+64*d ≤ stack := by omega
  have hPChild : ∀ i < d, complexWord descended.memory (base+32*n) i = p.coeff i := by
    intro i hi
    have hDesc := complexWord_of_word_copy copied.memory descended.memory (base+32*n) (base+32*n) d
      (fun j hj => hfD _ (Or.inl (by omega))) i hi
    have hCopy := complexWord_of_word_copy s.memory copied.memory
      (base+8*n+2*d*rank) (base+32*n) d hwCL i hi
    exact hDesc.trans (hCopy.trans (hP i hi))
  have hQChild : ∀ i < d, complexWord descended.memory (base+32*n+2*d) i = q.coeff i := by
    intro i hi
    have hDesc := complexWord_of_word_copy copied.memory descended.memory
      (base+32*n+2*d) (base+32*n+2*d) d (fun j hj => hfD _ (Or.inl (by omega))) i hi
    have hCopy := complexWord_of_word_copy s.memory copied.memory
      (base+12*n+2*d*rank) (base+32*n+2*d) d hwCR i hi
    exact hDesc.trans (hCopy.trans (hQ i hi))
  obtain ⟨ti,final,heI,hpI,hNI,hBaseI,hStackI,hDepthI,hOneI,hLimitI,hwI,hfI,hiI,hrI,htI⟩ :=
    hChild p q (base+32*n) (stack+3) (depth+1) descended hp hq (by omega)
      hpD hND hBaseD hStackD hDepthD hPChild hQChild
  have hTrace : execute (controller k) (tc+25+ti) s = some final := by
    rw [execute_add,execute_add,heC,Option.bind_some,heD,Option.bind_some,heI]
  have hStackWord (i : ℕ) (hi : i < 3) : final.memory (stack+i) = descended.memory (stack+i) :=
    hfI _ (Or.inr (by omega)) (Or.inl (by omega))
  refine ⟨tc+25+ti,final,hTrace,hpI,hNI,hBaseI,hStackI,hDepthI,hOneI,hLimitI,hwI,
    ?_,?_,?_,?_,?_,?_,by omega⟩
  · exact (hStackWord 0 (by decide)).trans hwD0
  · exact (hStackWord 1 (by decide)).trans hwD1
  · exact (hStackWord 2 (by decide)).trans hwD2
  · intro a ha hs
    rw [hfI a (by dsimp [d] at *;omega) (by omega),hfD a (by omega),hfC a (by omega)]
  · intro r hr
    exact (hiI r hr).trans ((hiD r hr).trans (hiC r (by omega)))
  · intro r hr
    exact (hrI r hr).trans ((hrD r (by omega)).trans (hrC r (by omega)))

/-- Complete one real rank iteration, including the shared return handler and
    the copy into the parent's actual product slot. Only the lower-level
    execution theorem is used as the induction hypothesis. -/
theorem rank_execution (k level childClock n rank base stack depth : ℕ)
    (hk : 2 ≤ k) (hn : n = k*(k^level)) (hRank : rank < nodeCount k)
    (hSpace : base+64*n ≤ stack) (hChild : SubtreeRuns k level childClock)
    (p q : Polynomial ℂ) (hp : p.degree < k^level) (hq : q.degree < k^level)
    (s : MachineState) (hCtx : NodeContext k n (k^level) rank base stack depth s)
    (hP : ∀ i < k^level, complexWord s.memory (base+8*n+2*(k^level)*rank) i = p.coeff i)
    (hQ : ∀ i < k^level, complexWord s.memory (base+12*n+2*(k^level)*rank) i = q.coeff i) :
    ∃ steps final, execute (controller k) steps s = some final ∧
      NodeContext k n (k^level) (rank+1) base stack depth final ∧
      (∀ i < 2*(k^level)-1,
        complexWord final.memory (base+16*n+2*(2*(k^level)-1)*rank) i = (p*q).coeff i) ∧
      RankFrame base n (k^level) rank stack level s.memory final.memory ∧
      (∀ r, 1024 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) ∧ steps ≤ childClock+233*n := by
  let d := k^level
  change n = k*d at hn
  have hd : 1 ≤ d := by
    dsimp [d]
    have hPower := pow_pos (by omega : 0 < k) level
    omega
  obtain ⟨hNPos,hDLe,hKLe,hFit⟩ := node_positive k n d hk hd hn
  obtain ⟨tc,child,heC,hpC,hNC,hBaseC,hStackC,hDepthC,hOneC,hLimitC,hwC,
    hw0C,hw1C,hw2C,hfC,hiC,hrC,htC⟩ :=
    child_execution k level childClock n rank base stack depth hk hn hRank hSpace hChild
      p q hp hq s hCtx hP hQ
  obtain ⟨tr,returned,heR,hpR,hNR,hRankR,hDR,hStackR,hBaseR,hDepthR,hOutR,hmR,hiR,hCtlR,hrR,htR⟩ :=
    NLAToomDFSControlRefinement.return_execution_framed k n rank d base stack depth child
      hpC hNC hBaseC hStackC hDepthC hOneC hw0C hw1C hw2C
  have hOneR : returned.indices 116 = 1 :=
    (hCtlR 116 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hOneC
  have hLimitR : returned.indices 119 = nodeCount k :=
    (hCtlR 119 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hLimitC
  have hSlot : 2*(2*d-1)*rank+2*(2*d-1) ≤ 2*(2*d-1)*nodeCount k := by
    have h := Nat.mul_le_mul_left (2*(2*d-1)) (show rank+1 ≤ nodeCount k by omega)
    simpa only [Nat.mul_add,Nat.mul_one] using h
  have hSlots : 2*(2*d-1)*nodeCount k ≤ 8*n := by
    have hN := Nat.sub_le (2*k) 1
    have hD := Nat.sub_le (2*d) 1
    have hMul := Nat.mul_le_mul hN hD
    dsimp [nodeCount]
    nlinarith only [hn,hMul]
  obtain ⟨ts,final,heS,hpS,hRankS,hwS,hfS,hiS,hrS,htS⟩ :=
    child_product_execution k n rank d base (base+32*n+4*d) returned hd hpR hNR hRankR hDR
      hBaseR hOutR hOneR (Or.inl (by omega))
  have finalIndex (r : ℕ) (hr : 64 ≤ r) (hne : r ≠ 65)
      (hout : r ∉ [60,61,62,63,70,71,72,73,74,75]) :
      final.indices r = returned.indices r :=
    (hiS r hr hne).trans (address_frame {returned with pc := 0} r hout)
  obtain ⟨h70,h71,h72,h73,h75⟩ := address_values_all {returned with pc := 0}
  have finalAddress (r c : ℕ) (hr : 64 ≤ r) (hne : r ≠ 65)
      (hValue : (run NLAToomNodeLayout.addressAssignments {returned with pc := 0}).indices r =
        returned.indices 1001+c*returned.indices 64) : final.indices r = base+c*n := by
    rw [hiS r hr hne,hValue,hBaseR,hNR]
  have hCtxFinal : NodeContext k n d (rank+1) base stack depth final := {
    hpc := hpS
    hN := (finalIndex 64 (by decide) (by decide) (by decide)).trans hNR
    hD := (finalIndex 66 (by decide) (by decide) (by decide)).trans hDR
    hRank := hRankS
    hBase := (finalIndex 1001 (by decide) (by decide) (by decide)).trans hBaseR
    hStack := (finalIndex 1000 (by decide) (by decide) (by decide)).trans hStackR
    hDepth := (finalIndex 1002 (by decide) (by decide) (by decide)).trans hDepthR
    hOne := (finalIndex 116 (by decide) (by decide) (by decide)).trans hOneR
    hLimit := (finalIndex 119 (by decide) (by decide) (by decide)).trans hLimitR
    hOutput := finalAddress 70 4 (by decide) (by decide) h70
    hLeft := finalAddress 71 8 (by decide) (by decide) h71
    hRight := finalAddress 72 12 (by decide) (by decide) h72
    hProducts := finalAddress 73 16 (by decide) (by decide) h73
    hChild := finalAddress 75 32 (by decide) (by decide) h75 }
  have hTrace : execute (controller k) (tc+tr+ts) s = some final := by
    rw [execute_add,execute_add,heC,Option.bind_some,heR,Option.bind_some,heS]
  have htLocal := NLAToomDFSReturn.return_clock_local k n rank d hk hd hn hRank
  refine ⟨tc+tr+ts,final,hTrace,hCtxFinal,?_,?_,?_,?_,by omega⟩
  · intro i hi
    have hWord := complexWord_of_word_copy returned.memory final.memory (base+32*n+4*d)
      (base+16*n+2*(2*d-1)*rank) (2*d-1) hwS i hi
    rw [hmR] at hWord
    exact hWord.trans (hwC i hi)
  · intro a hProduct hChildArena hStack
    rw [hfS a hProduct,congrFun hmR a,hfC a hChildArena hStack]
  · intro r hr
    exact (finalIndex r (by omega) (by omega) (by simp;omega)).trans ((hiR r hr).trans (hiC r hr))
  · intro r hr
    exact (hrS r (by omega)).trans ((hrR r (by omega)).trans (hrC r hr))

end NLAToomDFSRankStep
