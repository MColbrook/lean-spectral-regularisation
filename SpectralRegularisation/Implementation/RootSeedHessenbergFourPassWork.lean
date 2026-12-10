module

public import SpectralRegularisation.Implementation.RootSeedHessenbergFourPassContractWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation NLARootSeedStages
open NLARootSeedPairCoefficients NLARootSeedRowColumnMix NLARootComplexPairMix

theorem four_passes {seed s : MachineState} (hc : Cache seed s) (hpc : s.pc=0)
    (p q : Fin (seed.indices 0)) (hp : seed.indices 20=p.val) (hq : seed.indices 21=q.val) (hpq : p ≠ q)
    (hSaved : coefficients s.registers 80=coefficients s.registers 60)
    (hHU : seed.indices 16+2*(seed.indices 0*seed.indices 0) ≤ seed.indices 15 ∨
      seed.indices 15+2*(seed.indices 0*seed.indices 0) ≤ seed.indices 16)
    (hHV : seed.indices 17+2*(seed.indices 0*seed.indices 0) ≤ seed.indices 15 ∨
      seed.indices 15+2*(seed.indices 0*seed.indices 0) ≤ seed.indices 17)
    (hUV : seed.indices 17+2*(seed.indices 0*seed.indices 0) ≤ seed.indices 16 ∨
      seed.indices 16+2*(seed.indices 0*seed.indices 0) ≤ seed.indices 17) :
    ∃f, StageRuns fourPassSources s (180*seed.indices 0+66) f ∧ FourPassOutput seed s f p q := by
  obtain ⟨rh,heRH,hhRH,heMH,hhMH,hcRH,hwRH,hsRH,hiRH,hrRH⟩:=
    row_call 48001 (by omega) hc hpc p q hp hq hpq
  obtain ⟨ru,heRU,hhRU,heMU,hhMU,hcRU,hwRU,hsRU,hiRU,hrRU⟩:=
    row_call 48002 (by omega) (hcRH.pc_transfer 0) rfl p q hp hq hpq
  let tr:=transposeRightState {ru with pc:=0}
  obtain ⟨heTR,hhTR⟩:=transposeRight_execute {ru with pc:=0} rfl
  have hdTR:=transpose_right_data {ru with pc:=0}
  have hcTR : Cache seed tr:=cache_transposed (hcRU.pc_transfer 0)
  obtain ⟨ch,heCH,hhCH,heMCH,hhMCH,hcCH,hwCH,hsCH,hiCH,hrCH⟩:=
    column_call 48001 (by omega) (hcTR.pc_transfer 0) rfl p q hp hq hpq
  obtain ⟨cv,heCV,hhCV,heMCV,hhMCV,hcCV,hwCV,hsCV,hiCV,hrCV⟩:=
    column_call 48003 (by omega) (hcCH.pc_transfer 0) rfl p q hp hq hpq
  let out:=restoreState {cv with pc:=0}
  obtain ⟨heOut,hhOut⟩:=restore_execute {cv with pc:=0} rfl
  have hNil : StageRuns [] {out with pc:=0} 0 {out with pc:=0}:=⟨rfl,rfl,rfl⟩
  have h13:=prepend_runs heOut hhOut hNil
  have h12:=prepend_runs heMCV hhMCV h13
  have h11:=prepend_runs heCV hhCV h12
  have h10:=prepend_runs heMCH hhMCH h11
  have h9:=prepend_runs heCH hhCH h10
  have h8:=prepend_runs heTR hhTR h9
  have h7:=prepend_runs heMU hhMU h8
  have h6:=prepend_runs heRU hhRU h7
  have h5:=prepend_runs heMH hhMH h6
  have h4:=prepend_runs heRH hhRH h5
  have hRuns : StageRuns fourPassSources s (180*seed.indices 0+66)
      (shiftedFinal fourPassSources {out with pc:=0}) := by
    convert h4 using 1 <;> dsimp [fourPassSources,shiftedFinal] <;> ring
  have hOutFrame:=restore_frame {cv with pc:=0}
  have hOutWords:=restore_values {cv with pc:=0} hcCV.zero
  have hcOut : Cache seed out:=hcCV.preserved (fun i hi =>
    hOutFrame.2.2 i (by unfold cacheIndex at hi;omega))
  have hEnd:=shiftedFinal_fields fourPassSources {out with pc:=0}
  have hCoeffRH (base : ℕ) (hb : 10 ≤ base) :
      coefficients rh.registers base=coefficients s.registers base :=
    coefficients_congr _ _ _ (fun j hj => hrRH _ (by omega))
  have hCoeffRU (base : ℕ) (hb : 10 ≤ base) :
      coefficients ru.registers base=coefficients s.registers base :=
    coefficients_congr _ _ _ (fun j hj => (hrRU _ (by omega)).trans (hrRH _ (by omega)))
  have hTR : coefficients tr.registers 60=(coefficients s.registers 68).transpose := by
    exact hdTR.2.2.1.trans (congrArg Matrix.transpose (hCoeffRU 68 (by decide)))
  have hCoeffCH : coefficients ch.registers 60=coefficients tr.registers 60 :=
    coefficients_congr _ _ _ (fun j hj => hrCH _ (by omega))
  have hRH : matrixWords rh.memory (seed.indices 15) (seed.indices 0)=
      mixRows p q (coefficients s.registers 60)
        (matrixWords s.memory (seed.indices 15) (seed.indices 0)) := by
    simpa only [hc.hbase] using hwRH
  have hRU : matrixWords ru.memory (seed.indices 16) (seed.indices 0)=
      mixRows p q (coefficients s.registers 60)
        (matrixWords rh.memory (seed.indices 16) (seed.indices 0)) := by
    simpa only [hcRH.ubase,hCoeffRH 60 (by decide)] using hwRU
  have hCH : matrixWords ch.memory (seed.indices 15) (seed.indices 0)=
      mixColumns p q (coefficients s.registers 68)
        (matrixWords tr.memory (seed.indices 15) (seed.indices 0)) := by
    simpa only [hcTR.hbase,hTR,Matrix.transpose_transpose] using hwCH
  have hCV : matrixWords cv.memory (seed.indices 17) (seed.indices 0)=
      mixColumns p q (coefficients s.registers 68)
        (matrixWords ch.memory (seed.indices 17) (seed.indices 0)) := by
    simpa only [hcCH.vbase,hCoeffCH,hTR,Matrix.transpose_transpose] using hwCV
  have fRH : SpanFrame s rh (seed.indices 15) (seed.indices 0) := by
    simpa only [hc.hbase] using hsRH
  have fRU : SpanFrame rh ru (seed.indices 16) (seed.indices 0) := by
    simpa only [SpanFrame,hcRH.ubase] using hsRU
  have fCH : SpanFrame tr ch (seed.indices 15) (seed.indices 0) := by
    simpa only [SpanFrame,hcTR.hbase] using hsCH
  have fCV : SpanFrame ch cv (seed.indices 17) (seed.indices 0) := by
    simpa only [SpanFrame,hcCH.vbase] using hsCV
  have hRH_U:=matrixWords_of_span_frame _ _ _ fRH hHU
  have hRH_V:=matrixWords_of_span_frame _ _ _ fRH hHV
  have hRU_H:=matrixWords_of_span_frame _ _ _ fRU hHU.symm
  have hRU_V:=matrixWords_of_span_frame _ _ _ fRU hUV
  have hCH_U:=matrixWords_of_span_frame _ _ _ fCH hHU
  have hCH_V:=matrixWords_of_span_frame _ _ _ fCH hHV
  have hCV_H:=matrixWords_of_span_frame _ _ _ fCV hHV.symm
  have hCV_U:=matrixWords_of_span_frame _ _ _ fCV hUV.symm
  have hFinalMem : (shiftedFinal fourPassSources {out with pc:=0}).memory=cv.memory :=
    hEnd.1.trans hOutFrame.1
  have hFinalReal (r : ℕ) (hr : (10 ≤ r ∧ r<60) ∨ 68 ≤ r) :
      (shiftedFinal fourPassSources {out with pc:=0}).registers r=s.registers r := by
    exact (congrFun (hEnd.2.1.trans hOutFrame.2.1) r).trans
      ((hrCV r (by omega)).trans ((hrCH r (by omega)).trans
        ((hdTR.2.2.2 r (by omega)).trans ((hrRU r (by omega)).trans (hrRH r (by omega))))))
  refine ⟨shiftedFinal fourPassSources {out with pc:=0},hRuns,?_⟩
  constructor
  · exact hcOut.preserved (fun i _ => congrFun hEnd.2.2 i)
  · exact (congrFun hEnd.2.2 0).trans (hOutWords.1.trans hcCV.count)
  · exact (congrFun hEnd.2.2 15).trans (hOutWords.2.1.trans hcCV.hbase)
  · exact (congrFun hEnd.2.2 16).trans (hOutWords.2.2.1.trans hcCV.ubase)
  · exact (congrFun hEnd.2.2 17).trans (hOutWords.2.2.2.1.trans hcCV.vbase)
  · exact (congrFun hEnd.2.2 18).trans (hOutWords.2.2.2.2.1.trans hcCV.bits)
  · exact (congrFun hEnd.2.2 19).trans (hOutWords.2.2.2.2.2.1.trans hcCV.column)
  · exact (congrFun hEnd.2.2 20).trans (hOutWords.2.2.2.2.2.2.1.trans hcCV.first)
  · exact (congrFun hEnd.2.2 21).trans (hOutWords.2.2.2.2.2.2.2.trans hcCV.second)
  · exact (coefficients_congr _ _ 80 (fun j hj => hFinalReal _ (by right;omega))).trans hSaved
  · exact coefficients_congr _ _ 68 (fun j hj => hFinalReal _ (by right;omega))
  · rw [hFinalMem,hCV_H,hCH,hdTR.1,hRU_H,hRH]
  · rw [hFinalMem,hCV_U,hCH_U,hdTR.1,hRU,hRH_U]
  · rw [hFinalMem,hCV,hCH_V,hdTR.1,hRU_V,hRH_V]
  · intro address hH hU hV
    exact (congrFun hFinalMem address).trans ((fCV address hV).trans
      ((fCH address hH).trans ((congrFun hdTR.1 address).trans
        ((fRU address hU).trans (fRH address hH)))))
  · intro i hi
    exact (congrFun hEnd.2.2 i).trans ((hOutFrame.2.2 i (by omega)).trans
      ((hiCV i hi).trans ((hiCH i hi).trans ((congrFun hdTR.2.1 i).trans
        ((hiRU i hi).trans (hiRH i hi))))))
  · exact hFinalReal

end NLARootSeedHessenbergPair
end
