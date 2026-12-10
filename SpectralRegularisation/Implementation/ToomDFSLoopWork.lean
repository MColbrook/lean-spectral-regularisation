module

/- Actual finite runtime-rank loop in the fixed shared-call-site controller. -/
public import SpectralRegularisation.Implementation.ToomDFSRankStepWork

@[expose] public section

noncomputable section
namespace NLAToomDFSLoop
open DeterministicSpectralRegularisation NLAToomDFSController NLAToomStridedGather
open NLAToomDFSInvariant NLAToomDFSRankStep

theorem evaluation_unchanged (k n d rank base stack level : ℕ) (old new : ℕ → ℝ)
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hn : n = k*d) (hRank : rank < nodeCount k)
    (hSpace : base+64*n ≤ stack) (hf : RankFrame base n d rank stack level old new)
    (shift j i : ℕ) (hShift : shift = 8 ∨ shift = 12) (hj : j < nodeCount k) (hi : i < d) :
    complexWord new (base+shift*n+2*d*j) i = complexWord old (base+shift*n+2*d*j) i := by
  have hBlock : 2*d*j+2*d ≤ 2*d*nodeCount k := by
    have h := Nat.mul_le_mul_left (2*d) (show j+1 ≤ nodeCount k by omega)
    simpa only [Nat.mul_add,Nat.mul_one] using h
  have hEvalSpan : 2*d*nodeCount k ≤ 4*n := by
    dsimp [nodeCount]
    nlinarith only [hn,Nat.sub_le (2*k) 1]
  have hRe : base+shift*n+2*d*j+2*i < base+16*n := by
    rcases hShift with rfl|rfl <;> omega
  have hIm : base+shift*n+2*d*j+2*i+1 < base+16*n := by
    rcases hShift with rfl|rfl <;> omega
  apply Complex.ext
  · exact RankFrame.below k n d rank stack level base old new hk hd hn hRank hSpace hf _ (by omega)
  · exact RankFrame.below k n d rank stack level base old new hk hd hn hRank hSpace hf _ (by omega)

theorem previous_product_unchanged (k n d rank base stack level : ℕ) (old new : ℕ → ℝ)
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hn : n = k*d) (hRank : rank < nodeCount k)
    (hSpace : base+64*n ≤ stack) (hf : RankFrame base n d rank stack level old new)
    (j i : ℕ) (hj : j < rank) (hi : i < 2*d-1) :
    complexWord new (base+16*n+2*(2*d-1)*j) i =
      complexWord old (base+16*n+2*(2*d-1)*j) i := by
  have hBlock : 2*(2*d-1)*j+2*(2*d-1) ≤ 2*(2*d-1)*rank := by
    have h := Nat.mul_le_mul_left (2*(2*d-1)) (show j+1 ≤ rank by omega)
    simpa only [Nat.mul_add,Nat.mul_one] using h
  apply Complex.ext
  · exact RankFrame.below k n d rank stack level base old new hk hd hn hRank hSpace hf _ (by omega)
  · exact RankFrame.below k n d rank stack level base old new hk hd hn hRank hSpace hf _ (by omega)

/-- All ranks really execute with one shared call/return site. The only
    recursive premise is the actual lower-level trace used in induction. -/
theorem ranks_execution (k level childClock n base stack depth : ℕ)
    (hk : 2 ≤ k) (hn : n = k*(k^level)) (hSpace : base+64*n ≤ stack)
    (hChild : SubtreeRuns k level childClock) (a b : Fin (2*k-1) → Polynomial ℂ)
    (ha : ∀ j, (a j).degree < k^level) (hb : ∀ j, (b j).degree < k^level)
    (remaining rank : ℕ) (hCount : rank+remaining = nodeCount k)
    (s : MachineState) (hCtx : NodeContext k n (k^level) rank base stack depth s)
    (hA : ∀ j : Fin (2*k-1), ∀ i < k^level,
      complexWord s.memory (base+8*n+2*(k^level)*j.val) i = (a j).coeff i)
    (hB : ∀ j : Fin (2*k-1), ∀ i < k^level,
      complexWord s.memory (base+12*n+2*(k^level)*j.val) i = (b j).coeff i)
    (hProducts : ∀ j : Fin (2*k-1), j.val < rank → ∀ i < 2*(k^level)-1,
      complexWord s.memory (base+16*n+2*(2*(k^level)-1)*j.val) i = (a j*b j).coeff i) :
    ∃ steps final, execute (controller k) steps s = some final ∧
      NodeContext k n (k^level) (nodeCount k) base stack depth final ∧
      (∀ j : Fin (2*k-1), ∀ i < 2*(k^level)-1,
        complexWord final.memory (base+16*n+2*(2*(k^level)-1)*j.val) i = (a j*b j).coeff i) ∧
      ArenaFrame base n stack (level+1) s.memory final.memory ∧
      (∀ r, 1024 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) ∧
      steps ≤ remaining*(childClock+233*n) := by
  have hd : 1 ≤ k^level := by
    have hPower := pow_pos (by omega : 0 < k) level
    omega
  induction remaining generalizing rank s with
  | zero =>
    have hRankEq : rank = nodeCount k := by omega
    refine ⟨0,s,rfl,by simpa only [hRankEq] using hCtx,?_,ArenaFrame.refl _ _ _ _ _,
      (by intro r hr;rfl),(by intro r hr;rfl),by omega⟩
    intro j i hi
    exact hProducts j (by have h := j.isLt;dsimp [nodeCount] at *;omega) i hi
  | succ remaining ih =>
    have hRankLt : rank < nodeCount k := by omega
    let j : Fin (2*k-1) := ⟨rank,hRankLt⟩
    obtain ⟨t,middle,he,hMiddle,hw,hf,hi,hr,ht⟩ :=
      rank_execution k level childClock n rank base stack depth hk hn hRankLt hSpace hChild
        (a j) (b j) (ha j) (hb j) s hCtx (hA j) (hB j)
    have hANew : ∀ v : Fin (2*k-1), ∀ i < k^level,
        complexWord middle.memory (base+8*n+2*(k^level)*v.val) i = (a v).coeff i := by
      intro v i hi
      exact (evaluation_unchanged k n (k^level) rank base stack level s.memory middle.memory
        hk hd hn hRankLt hSpace hf 8 v.val i (Or.inl rfl) v.isLt hi).trans (hA v i hi)
    have hBNew : ∀ v : Fin (2*k-1), ∀ i < k^level,
        complexWord middle.memory (base+12*n+2*(k^level)*v.val) i = (b v).coeff i := by
      intro v i hi
      exact (evaluation_unchanged k n (k^level) rank base stack level s.memory middle.memory
        hk hd hn hRankLt hSpace hf 12 v.val i (Or.inr rfl) v.isLt hi).trans (hB v i hi)
    have hProductsNew : ∀ v : Fin (2*k-1), v.val < rank+1 → ∀ i < 2*(k^level)-1,
        complexWord middle.memory (base+16*n+2*(2*(k^level)-1)*v.val) i = (a v*b v).coeff i := by
      intro v hv i hi
      by_cases hEq : v.val = rank
      · have hvj : v = j := Fin.ext hEq
        subst v
        exact hw i hi
      · have hOld : v.val < rank := by omega
        exact (previous_product_unchanged k n (k^level) rank base stack level s.memory middle.memory
          hk hd hn hRankLt hSpace hf v.val i hOld hi).trans (hProducts v hOld i hi)
    obtain ⟨tt,final,heTail,hFinal,hwFinal,hfFinal,hiFinal,hrFinal,htFinal⟩ :=
      ih (rank+1) (by omega) middle hMiddle hANew hBNew hProductsNew
    have hTrace : execute (controller k) (t+tt) s = some final := by
      rw [execute_add,he,Option.bind_some,heTail]
    refine ⟨t+tt,final,hTrace,hFinal,hwFinal,?_,?_,?_,?_⟩
    · exact ArenaFrame.trans _ _ _ _ _ _ _
        (RankFrame.arena k n (k^level) rank stack level base s.memory middle.memory hk hd hn hRankLt hf)
        hfFinal
    · intro r hR
      exact (hiFinal r hR).trans (hi r hR)
    · intro r hR
      exact (hrFinal r hR).trans (hr r hR)
    · calc
        t+tt ≤ (childClock+233*n)+remaining*(childClock+233*n) := Nat.add_le_add ht htFinal
        _ = (remaining+1)*(childClock+233*n) := by ring

end NLAToomDFSLoop
