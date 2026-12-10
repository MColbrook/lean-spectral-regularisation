module

public import SpectralRegularisation.Implementation.PolynomialTileAccumulateGatherWork
public import SpectralRegularisation.Implementation.PolynomialTileAccumulateAddWork
public import SpectralRegularisation.Implementation.PolynomialTileAccumulateWritebackWork
public import SpectralRegularisation.Implementation.PolynomialTileAccumulateStateWork

@[expose] public section

noncomputable section
namespace NLAPolynomialTileAccumulateExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialTileAccumulateProgram NLAPolynomialTileAccumulateData
open NLAPolynomialTileAccumulateControl NLAPolynomialTileAccumulateReady
open NLAPolynomialTileAccumulateGather NLAPolynomialTileAccumulateAdd
open NLAPolynomialTileAccumulateWriteback NLAPolynomialTileAccumulateState

theorem tileProgram_correct (L : Layout) (s : MachineState) (hpc : s.pc=0)
    (hi : Inputs L s) (hCols : L.cols ≤ L.order)
    (hBefore : L.output+2*(L.rows*rowStride L+L.cols*L.count+L.count) ≤ L.temporary)
    (hSeparate : L.tile+2*temporaryCount L ≤ L.temporary) :
    ∃ ticks t, execute tileProgram ticks s=some t ∧ Halted tileProgram t ∧ t.pc=address 9 ∧
      ticks ≤ L.order*L.order*(42*L.count+41)+copiedRows L*(12*rowStride L+16)+135 ∧
      Updated L s.memory t.memory ∧
      t.indices 0=L.rows ∧ t.indices 1=L.cols ∧ t.indices 2=L.count ∧
      t.indices 15=L.output ∧ t.indices 16=temporaryEnd L ∧
      (∀ z, (z < L.output ∨ L.output+2*(L.rows*rowStride L) ≤ z) →
        (z < L.temporary ∨ temporaryEnd L ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 13500 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ready,hs,hpr,hcr,hsm,hsr,hsi⟩ := setup_execute L s hpc hi
  obtain ⟨tg,g,hg,hpg,htg,hcg,hG,hgm,hgi,hgr⟩ := gather_execute L ready hpr hcr hBefore
  obtain ⟨alpha,halpha,hpa,hca,hOne,ham,hai,har⟩ := alpha_execute L g hpg hcg
  obtain ⟨ta,a,ha,hpa2,hta,hcA,hAdd,hamem,haidx,hareal⟩ :=
    add_execute L alpha hpa hca hOne hSeparate
  obtain ⟨tw,w,hw,hpw,htw,hcw,hCopy,hwm,hwi,hwr⟩ :=
    writeback_execute L a hpa2 hcA hCols hBefore
  have hWrites : ∀ a∈returnAssignments, destination a < 13400 := by
    simp [returnAssignments,destination]
  obtain ⟨t,hr,hpt,hct,hrm,hrr,hridx⟩ := assignments_execute L returnAssignments 8 9
    (by decide) rfl hWrites w hpw hcw
  have hr6 : execute tileProgram 6 w=some t := by simpa [returnAssignments] using hr
  have he : execute tileProgram (25+tg+3+ta+tw+6) s=some t := by
    rw [execute_add,execute_add,execute_add,execute_add,execute_add,
      hs,Option.bind_some,hg,Option.bind_some,halpha,Option.bind_some,
      ha,Option.bind_some,hw,Option.bind_some]
    exact hr6
  have hReturn : t.indices 0=L.rows ∧ t.indices 1=L.cols ∧ t.indices 2=L.count ∧
      t.indices 15=L.output ∧ t.indices 16=temporaryEnd L := by
    simpa only [hridx] using return_ready L w hcw
  have hGathered : NLABatchedPolynomialWindowData.Completed (windowLayout L) g.memory s.memory
      (L.order*L.order) := by simpa only [hsm] using hG
  have hPrefix (z : ℕ) (hz : z < L.temporary) : g.memory z=s.memory z :=
    (hgm z (Or.inl hz)).trans (congrFun hsm z)
  have hAddOriginal (i : ℕ) (hi : i < temporaryCount L) :
      NLAToomWeightedAccumulate.complexWord a.memory L.temporary i=
        NLAToomWeightedAccumulate.complexWord g.memory L.temporary i+
        NLAToomWeightedAccumulate.complexWord s.memory L.tile i := by
    have hTile : NLAToomWeightedAccumulate.complexWord g.memory L.tile i=
        NLAToomWeightedAccumulate.complexWord s.memory L.tile i := by
      apply Complex.ext
      · exact hPrefix (L.tile+2*i) (by omega)
      · exact hPrefix (L.tile+2*i+1) (by omega)
    simpa only [ham,hTile] using hAdd i hi
  refine ⟨25+tg+3+ta+tw+6,t,he,program_halted t hpt,hpt,?_,?_,
    hReturn.1,hReturn.2.1,hReturn.2.2.1,hReturn.2.2.2.1,hReturn.2.2.2.2,?_,
    (execute_frames _ s t he).1,(execute_frames _ s t he).2⟩
  · dsimp only [temporaryCount] at hta
    nlinarith only [htg,hta,htw]
  · intro row hrow col hcol k hk
    have hb:=retained_bounds L row col hrow hcol hCols
    have hm:=Nat.mul_le_mul_right L.count (show row*L.order+col+1 ≤ L.order*L.order by omega)
    have hFlat : (row*L.order+col)*L.count+k < temporaryCount L := by
      dsimp only [temporaryCount]
      nlinarith only [hm,hk]
    rw [hrm,writeback_coefficient L a.memory w.memory hCopy row col k hrow hcol hk]
    change NLAToomWeightedAccumulate.complexWord a.memory L.temporary
      ((row*L.order+col)*L.count+k)=_
    rw [hAddOriginal _ hFlat]
    change coefficient g.memory L.temporary L.order L.count row col k+
      coefficient s.memory L.tile L.order L.count row col k=_
    rw [gathered_coefficient L s.memory g.memory hGathered row col k hrow hcol hk hCols]
  · intro z hz hzt
    exact (congrFun hrm z).trans
      ((hwm z (writeback_frame_from_global L z hz)).trans
        ((hamem z hzt).trans ((congrFun ham z).trans
          ((hgm z hzt).trans (congrFun hsm z)))))

end NLAPolynomialTileAccumulateExecution
