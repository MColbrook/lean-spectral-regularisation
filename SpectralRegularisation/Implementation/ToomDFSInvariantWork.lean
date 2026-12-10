module

/- Memory/context contracts used by the actual rank/level induction.
   SubtreeRuns is a specification; its all-level inhabitance is not assumed. -/
public import SpectralRegularisation.Implementation.ToomDFSControlRefinementWork

@[expose] public section

noncomputable section
namespace NLAToomDFSInvariant
open DeterministicSpectralRegularisation NLAToomDFSController NLAToomStridedGather

/-- Only a node's result/scratch arena and its relative-metadata stack can change. -/
def ArenaFrame (base n stack level : ℕ) (old new : ℕ → ℝ) : Prop :=
  ∀ a, (a < base+4*n ∨ base+64*n ≤ a) →
    (a < stack ∨ stack+3*level ≤ a) → new a = old a

theorem ArenaFrame.refl (base n stack level : ℕ) (memory : ℕ → ℝ) :
    ArenaFrame base n stack level memory memory := by intro a ha hs;rfl

theorem ArenaFrame.trans (base n stack level : ℕ) (a b c : ℕ → ℝ)
    (hab : ArenaFrame base n stack level a b) (hbc : ArenaFrame base n stack level b c) :
    ArenaFrame base n stack level a c := by
  intro x hx hs
  exact (hbc x hx hs).trans (hab x hx hs)

theorem frame_of_arena_interval (base n stack level destination count : ℕ) (old new : ℕ → ℝ)
    (hLow : base+4*n ≤ destination) (hHigh : destination+count ≤ base+64*n)
    (hFrame : ∀ a, a < destination ∨ destination+count ≤ a → new a = old a) :
    ArenaFrame base n stack level old new := by
  intro a ha hs
  exact hFrame a (by omega)

theorem frame_of_stack_push (base n stack level : ℕ) (old new : ℕ → ℝ)
    (hFrame : ∀ a, a < stack ∨ stack+3 ≤ a → new a = old a) :
    ArenaFrame base n stack (level+1) old new := by
  intro a ha hs
  exact hFrame a (by omega)

theorem frame_child_lift (base n d stack level : ℕ) (old new : ℕ → ℝ)
    (hFit : 32*n+64*d ≤ 64*n)
    (hFrame : ArenaFrame (base+32*n) d (stack+3) level old new) :
    ArenaFrame base n stack (level+1) old new := by
  intro a ha hs
  exact hFrame a (by omega) (by omega)

theorem ArenaFrame.inputs (base n stack level : ℕ) (old new : ℕ → ℝ)
    (hFrame : ArenaFrame base n stack level old new) (hSpace : base+64*n ≤ stack)
    (i : ℕ) (hi : i < 4*n) : new (base+i) = old (base+i) := by
  exact hFrame (base+i) (Or.inl (by omega)) (Or.inl (by omega))

theorem complexWord_of_word_copy (old new : ℕ → ℝ) (source destination count : ℕ)
    (hWords : ∀ i < 2*count, new (destination+i) = old (source+i))
    (i : ℕ) (hi : i < count) : complexWord new destination i = complexWord old source i := by
  apply Complex.ext
  · exact hWords (2*i) (by omega)
  · simpa only [complexWord,Nat.add_assoc] using hWords (2*i+1) (by omega)

/-- A fixed-program trace contract for one padded subtree. Its level is a proof
    parameter, never a dynamic opcode or code-generation input. -/
def SubtreeRuns (k level clock : ℕ) : Prop :=
  ∀ (p q : Polynomial ℂ) (base stack depth : ℕ) (s : MachineState),
    p.degree < k^level → q.degree < k^level → base+64*(k^level) ≤ stack →
    s.pc = 0 → s.indices 64 = k^level → s.indices 1001 = base →
    s.indices 1000 = stack → s.indices 1002 = depth →
    (∀ i < k^level, complexWord s.memory base i = p.coeff i) →
    (∀ i < k^level, complexWord s.memory (base+2*(k^level)) i = q.coeff i) →
    ∃ steps final, execute (controller k) steps s = some final ∧ final.pc = address k 14 ∧
      final.indices 64 = k^level ∧ final.indices 1001 = base ∧
      final.indices 1000 = stack ∧ final.indices 1002 = depth ∧
      final.indices 116 = 1 ∧ final.indices 119 = nodeCount k ∧
      (∀ i < 2*(k^level)-1, complexWord final.memory (base+4*(k^level)) i = (p*q).coeff i) ∧
      ArenaFrame base (k^level) stack level s.memory final.memory ∧
      (∀ r, 1024 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) ∧ steps ≤ clock

theorem subtree_zero (k : ℕ) : SubtreeRuns k 0 29 := by
  simp only [SubtreeRuns,pow_zero]
  intro p q base stack depth s hp hq hSpace hpc hN hBase hStack hDepth hP hQ
  obtain ⟨final,he,hpcFinal,hw,hf,hOne,hLimit,hi,hr⟩ :=
    NLAToomDFSControlRefinement.leaf_execution_framed k base s hpc hN hBase
  refine ⟨29,final,he,hpcFinal,(hi 64 (by decide)).trans hN,
    (hi 1001 (by decide)).trans hBase,(hi 1000 (by decide)).trans hStack,
    (hi 1002 (by decide)).trans hDepth,hOne,hLimit,?_,?_,?_,?_,by omega⟩
  · intro i hi
    have hi0 : i = 0 := by omega
    subst i
    have hp0 := hP 0 (by decide)
    have hq0 := hQ 0 (by decide)
    simp only [Nat.mul_one] at hq0
    have hWord : complexWord final.memory (base+4) 0 =
        complexWord s.memory base 0*complexWord s.memory (base+2) 0 := by
      simpa only [complexWord,NLAComplexScalarProduct.complexWord,Nat.mul_zero,Nat.add_zero] using hw
    rw [hp0,hq0] at hWord
    simpa using hWord
  · intro a ha hs
    exact hf a (by omega) (by omega)
  · intro r hR
    exact hi r (by simp;omega)
  · intro r hR
    exact hr r (by omega)

end NLAToomDFSInvariant
