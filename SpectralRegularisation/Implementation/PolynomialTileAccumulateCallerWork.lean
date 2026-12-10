module

public import SpectralRegularisation.Implementation.PolynomialTileAccumulateExecutionWork

@[expose] public section

noncomputable section
namespace NLAPolynomialTileAccumulateCaller
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialTileAccumulateProgram NLAPolynomialTileAccumulateData
open NLAPolynomialTileAccumulateState

theorem tileProgram_in_caller (before after : Program) (stop : Instruction)
    (L : Layout) (s : MachineState) (hpc : s.pc=before.length)
    (hi : Inputs L s) (hCols : L.cols ≤ L.order)
    (hBefore : L.output+2*(L.rows*rowStride L+L.cols*L.count+L.count) ≤ L.temporary)
    (hSeparate : L.tile+2*temporaryCount L ≤ L.temporary) :
    ∃ ticks t, execute (embedProgram before tileProgram after stop) ticks s=some t ∧
      (embedProgram before tileProgram after stop)[t.pc]?=some stop ∧
      t.pc=before.length+address 9 ∧
      ticks ≤ L.order*L.order*(42*L.count+41)+copiedRows L*(12*rowStride L+16)+135 ∧
      Updated L s.memory t.memory ∧
      t.indices 0=L.rows ∧ t.indices 1=L.cols ∧ t.indices 2=L.count ∧
      t.indices 15=L.output ∧ t.indices 16=temporaryEnd L ∧
      (∀ z, (z < L.output ∨ L.output+2*(L.rows*rowStride L) ≤ z) →
        (z < L.temporary ∨ temporaryEnd L ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 13500 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState := {s with pc:=0}
  have hiInitial : Inputs L initial := by
    rcases hi with ⟨h0,h1,h2,h3,h4,h15,h16,h17⟩
    exact ⟨h0,h1,h2,h3,h4,h15,h16,h17⟩
  obtain ⟨ticks,t,he,hh,hpt,ht,hu,h0,h1,h2,h15,h16,hm,hidx,hr⟩ :=
    NLAPolynomialTileAccumulateExecution.tileProgram_correct L initial rfl hiInitial hCols hBefore hSeparate
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length t,?_,?_,?_,ht,hu,h0,h1,h2,h15,h16,hm,hidx,hr⟩
  · simpa only [hStart] using embedProgram_execute before tileProgram after stop ticks initial t he
  · exact embedProgram_halt_target before tileProgram after stop t hh
  · change before.length+t.pc=before.length+address 9
    rw [hpt]

end NLAPolynomialTileAccumulateCaller
