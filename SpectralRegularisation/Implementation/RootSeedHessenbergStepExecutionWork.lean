module

public import SpectralRegularisation.Implementation.RootSeedHessenbergStepContractWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation NLARootSeedStages
open NLARootSeedPairCoefficients NLARootSeedRowColumnMix NLARootSeedSparsePair
open NLARootSeedHessenbergStep
open scoped Matrix.Norms.L2Operator

theorem stepProgram_correct (s : MachineState) (hpc : s.pc=0)
    (p q col : Fin (s.indices 0))
    (hp : s.indices 20=p.val) (hq : s.indices 21=q.val) (hcol : s.indices 19=col.val)
    (hpq : p ≠ q) (hci : col ≠ p) (hcj : col ≠ q)
    (hHU : s.indices 16+2*(s.indices 0*s.indices 0) ≤ s.indices 15 ∨
      s.indices 15+2*(s.indices 0*s.indices 0) ≤ s.indices 16)
    (hHV : s.indices 17+2*(s.indices 0*s.indices 0) ≤ s.indices 15 ∨
      s.indices 15+2*(s.indices 0*s.indices 0) ≤ s.indices 17)
    (hUV : s.indices 17+2*(s.indices 0*s.indices 0) ≤ s.indices 16 ∨
      s.indices 16+2*(s.indices 0*s.indices 0) ≤ s.indices 17) :
    ∃t f, execute stepProgram t s=some f ∧ Halted stepProgram f ∧
      t ≤ 180*s.indices 0+7*s.indices 18+224 ∧ StepOutput (s.indices 0) s f p q col := by
  let cap:=capturedState s
  obtain ⟨heCap,hhCap⟩:=captureProgram_execute s hpc
  have hCapValues:=capture_values s
  have hCapCount : cap.indices 0=s.indices 18:=hCapValues.1
  have hCapFrame:=capture_frame s
  obtain ⟨t,c,heC,hhC,htC,hC⟩:=pairProgram_correct {cap with pc:=0} rfl
  have hcC : Cache s c:=cache_normalised ((capture_cache s).pc_transfer 0) hC
  let sv:=saveLeftState {c with pc:=0}
  obtain ⟨heS,hhS⟩:=saveLeft_execute {c with pc:=0} rfl
  have hdS:=save_left_data {c with pc:=0}
  have hcS : Cache s sv:=cache_saved (hcC.pc_transfer 0)
  have hS60 : coefficients sv.registers 60=coefficients c.registers 60 :=
    coefficients_congr _ _ _ (fun j hj => hdS.2.2.2 _ (by left;omega))
  have hS68 : coefficients sv.registers 68=coefficients c.registers 68 :=
    coefficients_congr _ _ _ (fun j hj => hdS.2.2.2 _ (by left;omega))
  have hSaved : coefficients sv.registers 80=coefficients sv.registers 60 :=
    hdS.2.2.1.trans hS60.symm
  obtain ⟨fp,hRunsFP,hFP⟩:=four_passes (hcS.pc_transfer 0) rfl p q hp hq hpq
    hSaved hHU hHV hUV
  have h3:=prepend_runs heS hhS hRunsFP
  have h2:=prepend_runs heC hhC h3
  have h1:=prepend_runs heCap hhCap h2
  let f:=shiftedFinal [captureProgram,pairProgram,saveLeftProgram] fp
  have hRuns : StageRuns stepSources s
      (26+1+(t+1+(8+1+(180*s.indices 0+66)))) f := by
    simpa only [f,stepSources,fourPassSources,shiftedFinal,List.foldr_cons,List.foldr_nil] using h1
  have hEnd:=shiftedFinal_fields [captureProgram,pairProgram,saveLeftProgram] fp
  have hL : coefficients f.registers 80=coefficients c.registers 60 :=
    (congrArg (fun r => coefficients r 80) hEnd.2.1).trans (hFP.saved_left.trans hS60)
  have hR : coefficients f.registers 68=coefficients c.registers 68 :=
    (congrArg (fun r => coefficients r 68) hEnd.2.1).trans (hFP.saved_right.trans hS68)
  have hMemS : sv.memory=s.memory:=hdS.1.trans (hC.memory.trans hCapFrame.1)
  have hMH : matrixWords f.memory (s.indices 15) (s.indices 0)=
      sparsePair p q (coefficients c.registers 60)*
        matrixWords s.memory (s.indices 15) (s.indices 0)*sparsePair p q (coefficients c.registers 68) := by
    rw [hEnd.1,hFP.hmatrix,hS60,hS68,hMemS,mix_similarity p q hpq]
  have hMU : matrixWords f.memory (s.indices 16) (s.indices 0)=
      sparsePair p q (coefficients c.registers 60)*matrixWords s.memory (s.indices 16) (s.indices 0) := by
    rw [hEnd.1,hFP.umatrix,hS60,hMemS,mixRows_eq_left p q hpq]
  have hMV : matrixWords f.memory (s.indices 17) (s.indices 0)=
      matrixWords s.memory (s.indices 17) (s.indices 0)*sparsePair p q (coefficients c.registers 68) := by
    rw [hEnd.1,hFP.vmatrix,hS68,hMemS,mixColumns_eq_right p q hpq]
  have hX : (⟨cap.registers 0,cap.registers 1⟩ : ℂ)=
      matrixWords s.memory (s.indices 15) (s.indices 0) p col := by
    simpa only [hp,hcol,matrixWords] using hCapValues.2.1
  have hY : (⟨cap.registers 2,cap.registers 3⟩ : ℂ)=
      matrixWords s.memory (s.indices 15) (s.indices 0) q col := by
    simpa only [hq,hcol,matrixWords] using hCapValues.2.2
  have hKill : matrixWords f.memory (s.indices 15) (s.indices 0) q col=0 := by
    rw [hMH]
    by_cases hc : c.registers 4=0
    · have hcn : NLARootPairNormalisation.pairScale (cap.registers 0) (cap.registers 1)
          (cap.registers 2) (cap.registers 3)=0:=hC.scale.symm.trans hc
      have hr : c.registers 17=0 := by
        rw [hC.radius]
        simp [NLARootPairNormalisation.pairRadius,hcn]
      obtain ⟨hx0,hx1,hy0,hy1⟩:=hC.zero_iff.mp hr
      have hx : (⟨cap.registers 0,cap.registers 1⟩ : ℂ)=0 := by exact Complex.ext hx0 hx1
      have hy : (⟨cap.registers 2,cap.registers 3⟩ : ℂ)=0 := by exact Complex.ext hy0 hy1
      exact (similarity_zero_column p q hpq _ _ _ q col hci hcj
        (hX.symm.trans hx) (hY.symm.trans hy)).trans (hY.symm.trans hy)
    · rw [(matrices_positive hC hc).1]
      exact similarity_annihilates p q hpq _ col _ _ _ _ hX.symm hY.symm hci hcj
  have hQ:=matrices_quality hC
  have hEQ:=embedded_matrices_quality hC p q hpq
  have ht : t ≤ 7*s.indices 18+121 := by simpa only [hCapCount] using htC
  refine ⟨_,f,stages_execute hRuns,stages_halted hRuns,by omega,?_⟩
  constructor
  · exact (congrFun hEnd.2.2 0).trans hFP.count
  · exact (congrFun hEnd.2.2 15).trans hFP.hbase
  · exact (congrFun hEnd.2.2 16).trans hFP.ubase
  · exact (congrFun hEnd.2.2 17).trans hFP.vbase
  · exact (congrFun hEnd.2.2 18).trans hFP.bits
  · exact (congrFun hEnd.2.2 19).trans hFP.column
  · exact (congrFun hEnd.2.2 20).trans hFP.first
  · exact (congrFun hEnd.2.2 21).trans hFP.second
  · rw [hL,hR];exact hQ.1
  · rw [hL,hR];exact hQ.2.1
  · rw [hL];exact hQ.2.2.1
  · rw [hR];simpa only [hCapCount] using hQ.2.2.2
  · rw [hL,hR];exact hEQ.1
  · rw [hL,hR];exact hEQ.2.1
  · rw [hL];exact hEQ.2.2.1
  · rw [hR];simpa only [hCapCount] using hEQ.2.2.2
  · rw [hL,hR];exact hMH
  · rw [hL];exact hMU
  · rw [hR];exact hMV
  · exact hKill
  · intro address hH hU hV
    exact (congrFun hEnd.1 address).trans ((hFP.outside address hH hU hV).trans
      (congrFun hMemS address))
  · intro i hi
    exact (congrFun hEnd.2.2 i).trans ((hFP.indices i hi).trans
      ((congrFun hdS.2.1 i).trans ((hC.indices i (by right;omega)).trans
        (hCapFrame.2.2 i (by omega) (by right;omega)))))
  · intro r hr
    exact (congrFun hEnd.2.1 r).trans ((hFP.reals r (by right;omega)).trans
      ((hdS.2.2.2 r (by right;omega)).trans ((hC.reals r (by omega)).trans
        (hCapFrame.2.1 r (by omega)))))

theorem StepOutput.preserves_prefix {s f : MachineState} {p q col : Fin (s.indices 0)}
    (h : StepOutput (s.indices 0) s f p q col) (t : ℕ)
    (hH : hessenbergPrefix (matrixWords s.memory (s.indices 15) (s.indices 0)) t)
    (hp : t+1 ≤ p.val) (hq : t+1 ≤ q.val) (hpq : p ≠ q) :
    hessenbergPrefix (matrixWords f.memory (s.indices 15) (s.indices 0)) t := by
  rw [h.hmatrix]
  exact similarity_preserves_prefix p q hpq _ _ _ t hH hp hq

theorem StepOutput.preserves_other_entry {s f : MachineState} {p q col : Fin (s.indices 0)}
    (h : StepOutput (s.indices 0) s f p q col) (row : Fin (s.indices 0))
    (hpq : p ≠ q) (hri : row ≠ p) (hrj : row ≠ q) (hci : col ≠ p) (hcj : col ≠ q) :
    matrixWords f.memory (s.indices 15) (s.indices 0) row col=
      matrixWords s.memory (s.indices 15) (s.indices 0) row col := by
  rw [h.hmatrix]
  exact similarity_other_entry p q hpq _ _ _ row col hri hrj hci hcj

end NLARootSeedHessenbergPair
end
