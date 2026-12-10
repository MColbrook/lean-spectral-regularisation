module

public import SpectralRegularisation.Implementation.PolynomialProductTileExecutionWork

@[expose] public section

noncomputable section
namespace NLAPolynomialProductTileCaller
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialProductTileProgram NLAPolynomialProductTileData
open NLAPolynomialProductTileAlgebra NLAPolynomialProductTileExecution
variable {q R : ℕ}

theorem productTileProgram_in_caller (before after : Program) (stop : Instruction)
    (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 2 ≤ K) (hq : 2 ≤ q) (L : Layout) (s : MachineState) (hpc : s.pc=before.length)
    (hi : Inputs L s) (hCols : L.cols ≤ L.order) (hKeep : L.keep ≤ samples L)
    (hLeft : L.left+2*(L.order*L.order)*L.inputCount ≤ L.arena)
    (hRight : L.right+2*(L.order*L.order)*L.inputCount ≤ L.arena)
    (hBefore : L.output+2*(L.rows*(L.cols*L.keep)+L.cols*L.keep+L.keep) ≤ L.arena) :
    ∃ ticks t, execute (embedProgram before (productTileProgram K scheme) after stop) ticks s=some t ∧
      (embedProgram before (productTileProgram K scheme) after stop)[t.pc]?=some stop ∧
      t.pc=before.length+address K scheme 8 ∧
      ticks ≤ productTileClock K q R L ∧ Updated L s.memory t.memory ∧
      t.indices 0=L.rows ∧ t.indices 1=L.cols ∧ t.indices 2=L.keep ∧
      t.indices 15=L.output ∧ t.indices 16=temporaryEnd L ∧
      (∀ z, (z < L.output ∨ L.output+2*(L.rows*(L.cols*L.keep)) ≤ z) →
        (z < L.arena ∨ endAddress K q R L ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 14100 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState := {s with pc:=0}
  have hiInitial : Inputs L initial := by
    rcases hi with ⟨h0,h1,h2,h3,h4,h5,h15,h16,h17,h18⟩
    exact ⟨h0,h1,h2,h3,h4,h5,h15,h16,h17,h18⟩
  obtain ⟨ticks,t,he,hh,hpt,ht,hu,h0,h1,h2,h15,h16,hm,hidx,hr⟩:=
    productTileProgram_correct K scheme hK hq L initial rfl hiInitial hCols hKeep hLeft hRight hBefore
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length t,?_,?_,?_,ht,hu,h0,h1,h2,h15,h16,hm,hidx,hr⟩
  · simpa only [hStart] using embedProgram_execute before (productTileProgram K scheme) after stop ticks initial t he
  · exact embedProgram_halt_target before (productTileProgram K scheme) after stop t hh
  · change before.length+t.pc=before.length+address K scheme 8
    rw [hpt]

end NLAPolynomialProductTileCaller
