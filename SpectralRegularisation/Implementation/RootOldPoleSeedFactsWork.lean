module

public import SpectralRegularisation.Implementation.RootOldPoleInitialSourceWork

@[expose] public section

/-! The explicit seed facts consumed by the initial-reference caller.
These are a derived intermediate certificate, not extra Main premises.
Static dimension n keeps matrix norm instances unchanged under state
transport. The next bridge constructs this record from StrongNormalized. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleSeedFacts
open DeterministicSpectralRegularisation Matrix NLAMatrixMemoryRefinement
  NLARootSeedTriangularSubstitutionBounds
open scoped Matrix.Norms.L2Operator

def mat (n : ℕ) (s : MachineState) (slot : ℕ) : CMatrix n :=
  readMatrix s.memory (s.indices slot) n

def nodes (n : ℕ) (s : MachineState) : Fin n → ℂ :=
  fun i=>NLAPolynomialDegree.readComplex s.memory (s.indices 91081) i.val

def paperH (n : ℕ) (s : MachineState) : ℝ := (2:ℝ)^((256*n*s.indices 91010)^8)

structure SeedFacts (n : ℕ) (s : MachineState) (A Xold Yold : CMatrix n) : Prop where
  order : 2 ≤ n
  dimension : s.indices 0=n
  delta_positive : 0 < s.registers 90000
  delta_half : s.registers 90000 < 1/2
  level_positive : 1 ≤ s.indices 91010
  cover : 64*(n:ℝ)/s.registers 90000 ≤ (2:ℝ)^(s.indices 91010)
  input_norm : ‖A‖ ≤ 1
  b_span : s.indices 91086+2*(n*n) ≤ s.indices 31
  x_span : s.indices 91088+2*(n*n) ≤ s.indices 31
  y_span : s.indices 91089+2*(n*n) ≤ s.indices 31
  nodes_span : s.indices 91081+2*n ≤ s.indices 31
  error : ‖mat n s 91086-A‖ < s.registers 90000/4
  inverse : mat n s 91088*mat n s 91089=1 ∧ mat n s 91089*mat n s 91088=1
  diagonalization : mat n s 91086=mat n s 91088*diagonal (nodes n s)*mat n s 91089
  node_gap : ∀ i j,i≠j → s.registers 90000/(8*(n:ℝ)) ≤ ‖nodes n s i-nodes n s j‖
  node_norm : ∀ i,‖nodes n s i‖ ≤ 2
  raw_condition : ‖Xold‖*‖Yold‖ ≤ (51/50:ℝ)*
    (scale n 4 (s.registers 90000/(8*(n:ℝ))))^(4*n+1)
  right_bound : ‖mat n s 91088‖ ≤ (n:ℝ)
  dual_bound : ‖mat n s 91089‖ ≤ 2*(n:ℝ)*(‖Xold‖*‖Yold‖)
  individual : ‖mat n s 91088‖ ≤ paperH n s ∧ ‖mat n s 91089‖ ≤ paperH n s

theorem SeedFacts.pc_transfer {n : ℕ} {s : MachineState} {A Xold Yold : CMatrix n}
    (h : SeedFacts n s A Xold Yold) (pc : ℕ) : SeedFacts n {s with pc:=pc} A Xold Yold := by
  exact {h with}

theorem SeedFacts.transfer {n : ℕ} {old new : MachineState} {A Xold Yold : CMatrix n}
    (h : SeedFacts n old A Xold Yold) (hm : new.memory=old.memory)
    (hi : ∀ i,i∈[0,31,91010,91081,91086,91088,91089] → new.indices i=old.indices i)
    (hr : new.registers 90000=old.registers 90000) : SeedFacts n new A Xold Yold := by
  have h0:=hi 0 (by decide)
  have h31:=hi 31 (by decide)
  have hL:=hi 91010 (by decide)
  have h81:=hi 91081 (by decide)
  have h86:=hi 91086 (by decide)
  have h88:=hi 91088 (by decide)
  have h89:=hi 91089 (by decide)
  have hB : mat n new 91086=mat n old 91086 := by unfold mat;rw [hm,h86]
  have hX : mat n new 91088=mat n old 91088 := by unfold mat;rw [hm,h88]
  have hY : mat n new 91089=mat n old 91089 := by unfold mat;rw [hm,h89]
  have hNodes : nodes n new=nodes n old := by unfold nodes;rw [hm,h81]
  have hH : paperH n new=paperH n old := by unfold paperH;rw [hL]
  refine {
    order:=h.order
    dimension:=h0.trans h.dimension
    delta_positive:=?_
    delta_half:=?_
    level_positive:=?_
    cover:=?_
    input_norm:=h.input_norm
    b_span:=?_
    x_span:=?_
    y_span:=?_
    nodes_span:=?_
    error:=?_
    inverse:=?_
    diagonalization:=?_
    node_gap:=?_
    node_norm:=?_
    raw_condition:=?_
    right_bound:=?_
    dual_bound:=?_
    individual:=?_ }
  · rw [hr];exact h.delta_positive
  · rw [hr];exact h.delta_half
  · rw [hL];exact h.level_positive
  · rw [hr,hL];exact h.cover
  · rw [h86,h31];exact h.b_span
  · rw [h88,h31];exact h.x_span
  · rw [h89,h31];exact h.y_span
  · rw [h81,h31];exact h.nodes_span
  · rw [hB,hr];exact h.error
  · rw [hX,hY];exact h.inverse
  · rw [hB,hX,hY,hNodes];exact h.diagonalization
  · rw [hr,hNodes];exact h.node_gap
  · rw [hNodes];exact h.node_norm
  · rw [hr];exact h.raw_condition
  · rw [hX];exact h.right_bound
  · rw [hY];exact h.dual_bound
  · rw [hX,hY,hH];exact h.individual

end NLARootOldPoleSeedFacts
end
