module

public import SpectralRegularisation.Implementation.PolynomialExpLogPrefixWork
public import SpectralRegularisation.Implementation.PolynomialExpProjectionWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
namespace NLAPolynomialExpCorrectionPrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
open NLAPolynomialExpProgram NLAPolynomialExpSetup NLAPolynomialExpLayout NLAPolynomialExpState
open NLAPolynomialExpPrimitiveCalls NLAPolynomialExpNonlinearCalls NLAPolynomialExpControl
open NLAPolynomialExpProjection

theorem correction_prefix_execution (k d B : ℕ) (g L : Polynomial ℂ)
    (hg : g.degree<((2^d:ℕ):WithBot ℕ)) (hL : L.degree<((2^d:ℕ):WithBot ℕ))
    (s : MachineState) (hpc : s.pc=address k 12) (hData : RoundData k d B s) (hB : s.indices 5004=B)
    (hG : ∀ i<2^d, readComplex s.memory B i=g.coeff i)
    (hLog : ∀ i<2^d, readComplex s.memory (logBase (2^d) B) i=L.coeff i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 19 ∧
      ticks≤32*(2^d)+38 ∧
      (∀ i<2^d, readComplex final.memory (logBase (2^d) B) i=(1+g-L).coeff i) ∧
      (∀ z, z<logBase (2^d) B ∨ logBase (2^d) B+2*(2^d)≤z → final.memory z=s.memory z) ∧
      (∀ r, 5000≤r → r≤5020 → final.indices r=s.indices r) ∧
      (∀ r, 5050≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  let P := 2^d
  let H := logBase P B
  let a := prepared k 12 13 axpyAssignments s
  have heA : execute (rootProgram k) 5 s=some a := setup_execution k 12 13 axpyAssignments (by decide) rfl s hpc
  have hmA : a.memory=s.memory := setup_memory k 12 13 axpyAssignments s
  have hiA (r : ℕ) (hLo : 5000≤r) (hHi : r≤5020) : a.indices r=s.indices r := by
    apply setup_index
    simp [axpyAssignments,NLANaturalIndexCode.destination]
    omega
  let n := callResult k 13 14 (negativeResult {a with pc := 0})
  have heNeg : execute (rootProgram k) 3 a=some n :=
    (negative_call k a (prepared_pc k 12 13 axpyAssignments s)).1
  have hNeg8 : n.registers 8 = -1 := by
    simp [n,callResult,NLAToomDFSController.jumpState,relocateState,negativeResult]
  have hNeg9 : n.registers 9 = 0 := rfl
  have hmN : n.memory=s.memory := by
    simpa only [n,callResult,NLAToomDFSController.jumpState,relocateState,negativeResult] using hmA
  have hiN (r : ℕ) (hLo : 5000≤r) (hHi : r≤5020) : n.indices r=s.indices r := hiA r hLo hHi
  have hv := round_values {s with pc := 0}
  have hCount : n.indices 0=P := hv.2.2.2.2.2.1.trans hData.capacity
  have hSource : n.indices 16=B := hv.2.2.2.2.2.2.1.trans hB
  have hOutput : n.indices 17=H := hv.2.2.2.2.2.2.2.1.trans hData.logPointer
  have hScalar : NLAToomWeightedAccumulate.inputValue n=(-1 : ℂ) := by
    change Complex.mk (n.registers 8) (n.registers 9)=(-1 : ℂ)
    rw [hNeg8,hNeg9]
    apply Complex.ext <;> simp
  have hSep : B+2*P≤H := by dsimp [H,logBase];omega
  obtain ⟨ts,subtracted,heSub,hpcSub,htSub,hwSub,hmSub,hiSub,hrSub⟩ :=
    subtract_execution k P B H L g n (call_pc k 13 14 _) hCount hSource hOutput hScalar (Or.inr hSep)
      (by simpa only [hmN] using hLog) (by simpa only [hmN] using hG)
  have hiS (r : ℕ) (hLo : 5000≤r) (hHi : r≤5020) : subtracted.indices r=s.indices r :=
    (hiSub r (by omega)).trans (hiN r hLo hHi)
  let ia := prepared k 15 16 correctionIncrementAssignments subtracted
  have heIA : execute (rootProgram k) 3 subtracted=some ia :=
    setup_execution k 15 16 correctionIncrementAssignments (by decide) rfl subtracted hpcSub
  have hmIA : ia.memory=subtracted.memory := setup_memory k 15 16 correctionIncrementAssignments subtracted
  have hiIA (r : ℕ) (hLo : 5000≤r) (hHi : r≤5020) : ia.indices r=s.indices r := by
    have hx : ia.indices r=subtracted.indices r := by
      apply setup_index
      simp [correctionIncrementAssignments,NLANaturalIndexCode.destination]
      omega
    exact hx.trans (hiS r hLo hHi)
  have hIncBase : ia.indices 15=H := by
    exact (small_values {subtracted with pc := 0}).2.2.2.1.trans
      ((hiS 5015 (by decide) (by decide)).trans hData.logPointer)
  obtain ⟨incremented,heInc,hpcInc,hwInc,hmInc,hiInc,hrInc⟩ :=
    increment_execution k 16 17 P H (by decide) rfl (pow_pos (by decide) _) (L-g) ia
      (prepared_pc k 15 16 correctionIncrementAssignments subtracted) hIncBase
      (by simpa only [hmIA] using hwSub)
  have hiI (r : ℕ) (hLo : 5000≤r) (hHi : r≤5020) : incremented.indices r=s.indices r :=
    (congrFun hiInc r).trans (hiIA r hLo hHi)
  let ca := prepared k 17 18 correctionAssignments incremented
  have heCA : execute (rootProgram k) 4 incremented=some ca :=
    setup_execution k 17 18 correctionAssignments (by decide) rfl incremented hpcInc
  have hmCA : ca.memory=incremented.memory := setup_memory k 17 18 correctionAssignments incremented
  have hiCA (r : ℕ) (hLo : 5000≤r) (hHi : r≤5020) : ca.indices r=s.indices r := by
    have hx : ca.indices r=incremented.indices r := by
      apply setup_index
      simp [correctionAssignments,NLANaturalIndexCode.destination]
      omega
    exact hx.trans (hiI r hLo hHi)
  have hvCA := round_values {incremented with pc := 0}
  have hCACount : ca.indices 0=P := hvCA.2.2.2.2.2.2.2.2.1.trans
    ((hiI 5010 (by decide) (by decide)).trans hData.capacity)
  have hCABase : ca.indices 15=H := hvCA.2.2.2.2.2.2.2.2.2.1.trans
    ((hiI 5015 (by decide) (by decide)).trans hData.logPointer)
  obtain ⟨final,heCorrection,hpcFinal,hwFinal,hmFinal,hiFinal,hrFinal⟩ :=
    correction_execution k P H ((L-g)+1) ca (prepared_pc k 17 18 correctionAssignments incremented)
      hCACount hCABase (by simpa only [hmCA] using hwInc)
  let tc := NLANewtonCorrectionMachine.correctionWork P+1
  have hClock : 5+(3+(ts+(3+(5+(4+tc)))))≤32*P+38 := by
    have ht := NLANewtonCorrectionMachine.correctionWork_bound P
    dsimp [tc]
    omega
  refine ⟨5+(3+(ts+(3+(5+(4+tc))))),final,?_,hpcFinal,hClock,?_,?_,?_,?_,?_⟩
  · rw [execute_add,heA,Option.bind_some,execute_add,heNeg,Option.bind_some,
      execute_add,heSub,Option.bind_some,execute_add,heIA,Option.bind_some,
      execute_add,heInc,Option.bind_some,execute_add,heCA,Option.bind_some,heCorrection]
  · intro i hi
    simpa only [correction_identity P (pow_pos (by decide) _) g L hg hL] using hwFinal i hi
  · intro z hz
    change z<H ∨ H+2*P≤z at hz
    have hn : z≠H := by rcases hz with hz|hz;omega;have hP : 0<P := pow_pos (by decide) _;omega
    exact (hmFinal z hz).trans ((congrFun hmCA z).trans ((hmInc z hn).trans
      ((congrFun hmIA z).trans ((hmSub z hz).trans (congrFun hmN z)))))
  · intro r hLo hHi
    exact (hiFinal r (by omega)).trans (hiCA r hLo hHi)
  · intro r hr
    have ha := setup_high_frame k 12 13 axpyAssignments s (by simp) r hr
    have hn : n.indices r=a.indices r := rfl
    have hs := hiSub r (by omega)
    have hia := setup_high_frame k 15 16 correctionIncrementAssignments subtracted (by simp) r hr
    have hca := setup_high_frame k 17 18 correctionAssignments incremented (by simp) r hr
    exact (hiFinal r (by omega)).trans (hca.trans ((congrFun hiInc r).trans (hia.trans (hs.trans (hn.trans ha)))))
  · intro r hr
    have ha := congrFun (setup_registers k 12 13 axpyAssignments s) r
    have hn : n.registers r=a.registers r := by
      simp [n,callResult,NLAToomDFSController.jumpState,relocateState,negativeResult,
        Function.update_of_ne (by omega : r≠8),Function.update_of_ne (by omega : r≠9)]
    exact (hrFinal r (by omega)).trans ((congrFun (setup_registers k 17 18 correctionAssignments incremented) r).trans
      ((hrInc r (by omega)).trans ((congrFun (setup_registers k 15 16 correctionIncrementAssignments subtracted) r).trans
      ((hrSub r (by omega)).trans (hn.trans ha)))))

end NLAPolynomialExpCorrectionPrefix
