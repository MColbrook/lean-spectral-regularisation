module

public import SpectralRegularisation.Implementation.PolynomialExpCorrectionPrefixWork
public import SpectralRegularisation.Implementation.PolynomialExpProductPrefixWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
namespace NLAPolynomialExpRound
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
open NLAPolynomialExpProgram NLAPolynomialExpLayout NLAPolynomialExpState
open NLAPolynomialExpLogPrefix NLAPolynomialExpCorrectionPrefix NLAPolynomialExpProductPrefix

def roundClock (k d : ℕ) : ℕ := NLAPolynomialLogExecution.logClock k (2^d) (2^d)+
  NLAToomRootExecution.rootClock k (2^d)+51*(2^d)+93

theorem round_execution (k d B j : ℕ) (hk : 2≤k) (hj : j<d) (g f : Polynomial ℂ)
    (hg : g.degree<((2^d:ℕ):WithBot ℕ)) (hf : f.degree<((2^d:ℕ):WithBot ℕ)) (hf0 : f.coeff 0=1)
    (s : MachineState) (hpc : s.pc=address k 9) (hData : RoundData k d B s)
    (hB : s.indices 5004=B) (hCounter : s.indices 5019=j)
    (hG : ∀ i<2^d, readComplex s.memory B i=g.coeff i)
    (hF : ∀ i<2^d, readComplex s.memory (currentBase (2^d) B) i=f.coeff i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 9 ∧
      ticks≤roundClock k d ∧ final.indices 5019=j+1 ∧
      (∀ i<2^d, readComplex final.memory (currentBase (2^d) B) i=
        (NLAFixedCapacityNewtonExp.fixedStep g f d).coeff i) ∧
      (∀ z, z<currentBase (2^d) B ∨ workspaceEnd k (2^d) B≤z → final.memory z=s.memory z) ∧
      (∀ r, 5000≤r → r≤5020 → r≠5019 → final.indices r=s.indices r) ∧
      (∀ r, 5050≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  let P := 2^d
  let F := currentBase P B
  let H := logBase P B
  let L := PowerSeries.trunc P (PowerSeries.logOf (f : PowerSeries ℂ))
  have hBound : H+2*P≤workspaceEnd k P B := by
    dsimp [H,logBase,workspaceEnd]
    have hMul := Nat.mul_le_mul_right P (show 6≤201*k+28 by omega)
    omega
  have hFE : F+2*P=H := (layout_order k P B).2.1
  have hBEnd : B+2*P≤H := by dsimp [H,logBase];omega
  have hFH : F≤H := by omega
  let entered : MachineState := {s with pc := address k 10}
  have heGuard : execute (rootProgram k) 1 s=some entered := by
    simpa only [hCounter,hData.depth,ite_eq_left hj,entered] using guard_execution k s hpc
  have hDataEntered : RoundData k d B entered := RoundData.transfer k d B s entered hData
    (by intro r hLo hHi hNe;rfl)
  obtain ⟨tl,logged,heLog,hpcLog,htLog,hwLog,hmLog,hiLog,hiLogHigh,hrLog⟩ :=
    log_prefix_execution k d B hk f hf hf0 entered rfl hDataEntered hF
  have hDataLog : RoundData k d B logged := RoundData.transfer k d B s logged hData
    (by intro r hLo hHi hNe;exact hiLog r (by omega) hHi)
  have hGLog : ∀ i<P, readComplex logged.memory B i=g.coeff i := by
    intro i hi
    exact (words_before_frame B P H entered logged hBEnd (fun z hz => hmLog z (Or.inl hz)) i hi).trans (hG i hi)
  have hFLog : ∀ i<P, readComplex logged.memory F i=f.coeff i := by
    intro i hi
    exact (words_before_frame F P H entered logged hFE.le (fun z hz => hmLog z (Or.inl hz)) i hi).trans (hF i hi)
  have hLDegree : L.degree<(P:WithBot ℕ) := PowerSeries.degree_trunc_lt _ _
  obtain ⟨tc,corrected,heCorrection,hpcCorrection,htCorrection,hwCorrection,hmCorrection,hiCorrection,hiCorrectionHigh,hrCorrection⟩ :=
    correction_prefix_execution k d B g L hg hLDegree logged hpcLog hDataLog
      ((hiLog 5004 (by decide) (by decide)).trans hB) hGLog hwLog
  have hDataCorrection : RoundData k d B corrected := RoundData.transfer k d B logged corrected hDataLog
    (by intro r hLo hHi hNe;exact hiCorrection r (by omega) hHi)
  have hFCorrection : ∀ i<P, readComplex corrected.memory F i=f.coeff i := by
    intro i hi
    exact (words_before_frame F P H logged corrected hFE.le (fun z hz => hmCorrection z (Or.inl hz)) i hi).trans (hFLog i hi)
  have hCounterCorrection : corrected.indices 5019=j :=
    (hiCorrection 5019 (by decide) (by decide)).trans ((hiLog 5019 (by decide) (by decide)).trans hCounter)
  obtain ⟨tp,final,heProduct,hpcFinal,htProduct,hCounterFinal,hwFinal,hmFinal,hiFinal,hiFinalHigh,hrFinal⟩ :=
    product_prefix_execution k d B j hk f (1+g-L) hf (correction_degree P (pow_pos (by decide) _) g L hg hLDegree)
      corrected hpcCorrection hDataCorrection hCounterCorrection hFCorrection hwCorrection
  refine ⟨1+(tl+(tc+tp)),final,?_,hpcFinal,?_,hCounterFinal,?_,?_,?_,?_,?_⟩
  · rw [execute_add,heGuard,Option.bind_some,execute_add,heLog,Option.bind_some,
      execute_add,heCorrection,Option.bind_some,heProduct]
  · dsimp [roundClock]
    omega
  · intro i hi
    exact (hwFinal i hi).trans (congrArg (fun p : Polynomial ℂ => p.coeff i) (fixedStep_from_prefix d g f hf0))
  · intro z hz
    have hOutsideH : z<H ∨ H+2*P≤z := hz.elim (fun h => Or.inl (h.trans_le hFH)) (fun h => Or.inr (hBound.trans h))
    have hOutsideLog : z<H ∨ workspaceEnd k P B≤z := hz.elim (fun h => Or.inl (h.trans_le hFH)) Or.inr
    exact (hmFinal z hz).trans ((hmCorrection z hOutsideH).trans (hmLog z hOutsideLog))
  · intro r hLo hHi hNe
    exact (hiFinal r hLo hHi hNe).trans ((hiCorrection r hLo hHi).trans (hiLog r hLo hHi))
  · intro r hr
    exact (hiFinalHigh r hr).trans ((hiCorrectionHigh r hr).trans (hiLogHigh r hr))
  · intro r hr
    exact (hrFinal r hr).trans ((hrCorrection r hr).trans (hrLog r hr))

end NLAPolynomialExpRound
