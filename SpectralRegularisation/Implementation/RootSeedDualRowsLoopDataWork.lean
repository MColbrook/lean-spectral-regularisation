module

public import SpectralRegularisation.Implementation.RootSeedDualRowsRoundWork

@[expose] public section

/-! Prefix-memory invariant for row-by-row actual dual construction. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedDualRowsLoopData
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
  NLARootSeedDualRowsProgram NLARootSeedDualRowsState NLARootSeedDualRowsData
open NLAVectorSquaredSumProgram

theorem round_initial_pc (n source destination j : ℕ) (initial final : MachineState) (pc : ℕ)
    (h : NLARootSeedDualRowsRound.Result n source destination j {initial with pc:=pc} final) :
    NLARootSeedDualRowsRound.Result n source destination j initial final := by
  exact {h with}

theorem words_prefix_congr (n base boundary : ℕ) (a b : ℕ → ℝ)
    (hSpan : base+2*n ≤ boundary) (h : ∀ x,x < boundary → a x=b x) :
    ∀ i,i < n → readComplex a base i = readComplex b base i := by
  intro i hi
  simp only [readComplex,h _ (by omega : base+2*i < boundary),
    h _ (by omega : base+2*i+1 < boundary)]

structure Invariant (n source destination j : ℕ) (initial s : MachineState) : Prop
    extends Fixed n source destination s where
  pc : s.pc = address 1
  counter : s.indices 94603 = j
  words : ∀ r,r < j → ∀ i,i < n → readComplex s.memory (destination+2*n*r) i =
    readComplex initial.memory (destination+2*n*r) i /
      ((value n 1 (source+2*n*r) initial.memory:ℝ):ℂ)
  memory : ∀ a,a < destination ∨ destination+2*n*j ≤ a → s.memory a = initial.memory a
  indices : ∀ i,90000 ≤ i → (i < 94600 ∨ 94700 ≤ i) → s.indices i = initial.indices i
  reals : ∀ i,67 ≤ i → s.registers i = initial.registers i

theorem initial_invariant (n source destination : ℕ) (initial : MachineState)
    (hn : initial.indices 94620 = n) (hs : initial.indices 94621 = source)
    (hd : initial.indices 94622 = destination) :
    Invariant n source destination 0 initial (callResult 0 1 (run initialAssignments initial)) := by
  refine ⟨(initial_fixed n source destination initial hn hs hd).transfer (fun _ _ => rfl),rfl,?_,?_,?_,?_,?_⟩
  · exact (initial_values initial).2.2.2.1
  · intro r hr;omega
  · intro a ha
    exact congrFun (run_memory initialAssignments initial) a
  · intro i hi hout
    exact initial_frame initial i hi hout
  · intro i hi
    exact congrFun (run_reals initialAssignments initial) i

theorem current_norm (n source destination j : ℕ) (initial s : MachineState)
    (h : Invariant n source destination j initial s) (hj : j < n)
    (hSeparate : source+2*(n*n) ≤ destination) :
    value n 1 (source+2*n*j) s.memory = value n 1 (source+2*n*j) initial.memory := by
  exact value_prefix_congr n source destination ⟨j,hj⟩ s.memory initial.memory hSeparate
    (fun a ha => h.memory a (Or.inl ha))

theorem round_invariant (n source destination j : ℕ) (initial s final : MachineState)
    (h : Invariant n source destination j initial s) (hj : j < n)
    (hSeparate : source+2*(n*n) ≤ destination)
    (hR : NLARootSeedDualRowsRound.Result n source destination j s final)
    (hpc : final.pc = address 1) :
    Invariant n source destination (j+1) initial final := by
  refine ⟨hR.toFixed,hpc,hR.counter,?_,?_,?_,?_⟩
  · intro r hr i hi
    by_cases hrj : r=j
    · subst r
      have hw := hR.words i hi
      have hWord : readComplex s.memory (destination+2*n*j) i =
          readComplex initial.memory (destination+2*n*j) i := by
        simp only [readComplex,h.memory _ (Or.inr (by omega : destination+2*n*j ≤ destination+2*n*j+2*i)),
          h.memory _ (Or.inr (by omega : destination+2*n*j ≤ destination+2*n*j+2*i+1))]
      rw [hWord,current_norm n source destination j initial s h hj hSeparate] at hw
      exact hw
    · have hr' : r < j := by omega
      have hb : destination+2*n*r+2*n ≤ destination+2*n*j := by
        have hm := Nat.mul_le_mul_left (2*n) (show r+1 ≤ j by omega)
        nlinarith
      have hw := words_prefix_congr n (destination+2*n*r) (destination+2*n*j)
        final.memory s.memory hb (fun a ha => hR.memory a (Or.inl ha)) i hi
      exact hw.trans (h.words r hr' i hi)
  · intro a ha
    have hEnd : destination+2*n*(j+1) = destination+2*n*j+2*n := by ring
    rw [hEnd] at ha
    have h0 : a < destination+2*n*j ∨ destination+2*n*j+2*n ≤ a := by omega
    have h1 : a < destination ∨ destination+2*n*j ≤ a := by omega
    exact (hR.memory a h0).trans (h.memory a h1)
  · intro i hi hout
    exact (hR.indices i hi hout).trans (h.indices i hi hout)
  · intro i hi
    exact (hR.reals i hi).trans (h.reals i hi)

end NLARootSeedDualRowsLoopData
end
