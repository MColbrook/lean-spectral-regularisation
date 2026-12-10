module

public import SpectralRegularisation.Implementation.PolynomialTileAccumulateCallerWork

@[expose] public section

/-! A new frame refinement. The old frozen endpoint excludes the whole global
output matrix; the actual writeback trace excludes only its clipped row span. -/
noncomputable section
namespace NLAPolynomialTileAccumulatePhysicalFrame
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialTileAccumulateProgram NLAPolynomialTileAccumulateData
open NLAPolynomialTileAccumulateControl NLAPolynomialTileAccumulateReady
open NLAPolynomialTileAccumulateGather NLAPolynomialTileAccumulateAdd
open NLAPolynomialTileAccumulateWriteback NLAPolynomialTileAccumulateState

theorem physical_frame (L : Layout) (s : MachineState) (hpc : s.pc=0)
    (hi : Inputs L s) (hCols : L.cols ≤ L.order)
    (hBefore : L.output+2*(L.rows*rowStride L+L.cols*L.count+L.count) ≤ L.temporary)
    (hSeparate : L.tile+2*temporaryCount L ≤ L.temporary)
    (ticks : ℕ) (final : MachineState) (heFinal : execute tileProgram ticks s=some final)
    (hhFinal : Halted tileProgram final) :
    ∀ z, (z < destinationStart L ∨ destinationStart L+copiedRows L*(2*rowStride L) ≤ z) →
      (z < L.temporary ∨ temporaryEnd L ≤ z) → final.memory z=s.memory z := by
  obtain ⟨ready,hs,hpr,hcr,hsm,hsr,hsi⟩:=setup_execute L s hpc hi
  obtain ⟨tg,g,hg,hpg,htg,hcg,hG,hgm,hgi,hgr⟩:=gather_execute L ready hpr hcr hBefore
  obtain ⟨alpha,halpha,hpa,hca,hOne,ham,hai,har⟩:=alpha_execute L g hpg hcg
  obtain ⟨ta,a,ha,hpa2,hta,hcA,hAdd,hamem,haidx,hareal⟩:=add_execute L alpha hpa hca hOne hSeparate
  obtain ⟨tw,w,hw,hpw,htw,hcw,hCopy,hwm,hwi,hwr⟩:=writeback_execute L a hpa2 hcA hCols hBefore
  have hWrites : ∀ a∈returnAssignments, destination a < 13400 := by
    simp [returnAssignments,destination]
  obtain ⟨t,hr,hpt,hct,hrm,hrr,hridx⟩:=assignments_execute L returnAssignments 8 9
    (by decide) rfl hWrites w hpw hcw
  have hr6 : execute tileProgram 6 w=some t := by simpa [returnAssignments] using hr
  have he : execute tileProgram (25+tg+3+ta+tw+6) s=some t := by
    rw [execute_add,execute_add,execute_add,execute_add,execute_add,
      hs,Option.bind_some,hg,Option.bind_some,halpha,Option.bind_some,
      ha,Option.bind_some,hw,Option.bind_some]
    exact hr6
  have hFinalEq:= (execute_halted_trace_unique tileProgram s t final _ ticks he heFinal
    (program_halted t hpt) hhFinal).2
  rw [←hFinalEq]
  intro z hz hzt
  exact (congrFun hrm z).trans ((hwm z hz).trans
    ((hamem z hzt).trans ((congrFun ham z).trans ((hgm z hzt).trans (congrFun hsm z)))))

theorem tileProgram_correct_physical (L : Layout) (s : MachineState) (hpc : s.pc=0)
    (hi : Inputs L s) (hCols : L.cols ≤ L.order)
    (hBefore : L.output+2*(L.rows*rowStride L+L.cols*L.count+L.count) ≤ L.temporary)
    (hSeparate : L.tile+2*temporaryCount L ≤ L.temporary) :
    ∃ ticks t, execute tileProgram ticks s=some t ∧ Halted tileProgram t ∧ t.pc=address 9 ∧
      ticks ≤ L.order*L.order*(42*L.count+41)+copiedRows L*(12*rowStride L+16)+135 ∧
      Updated L s.memory t.memory ∧
      t.indices 0=L.rows ∧ t.indices 1=L.cols ∧ t.indices 2=L.count ∧
      t.indices 15=L.output ∧ t.indices 16=temporaryEnd L ∧
      (∀ z, (z < destinationStart L ∨ destinationStart L+copiedRows L*(2*rowStride L) ≤ z) →
        (z < L.temporary ∨ temporaryEnd L ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 13500 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ticks,t,he,hh,hpt,ht,hu,h0,h1,h2,h15,h16,hm,hidx,hr⟩:=
    NLAPolynomialTileAccumulateExecution.tileProgram_correct L s hpc hi hCols hBefore hSeparate
  exact ⟨ticks,t,he,hh,hpt,ht,hu,h0,h1,h2,h15,h16,
    physical_frame L s hpc hi hCols hBefore hSeparate ticks t he hh,hidx,hr⟩

end NLAPolynomialTileAccumulatePhysicalFrame
