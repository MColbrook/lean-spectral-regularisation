module

/- Execute the computed reciprocal/derivative product and finite integration.
   The final value is the actual formal logarithm prefix, not an input table. -/
public import SpectralRegularisation.Implementation.PolynomialLogPadPrefixWork

@[expose] public section

noncomputable section
namespace NLAPolynomialLogFinish
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial NLANewtonReciprocal
open NLAPolynomialPrefixIntegral NLAPolynomialLogPrefix
open NLAPolynomialLogProgram NLAPolynomialLogSetup NLAPolynomialLogCalls NLAPolynomialLogState
open NLAPolynomialLogLayout
open scoped PowerSeries

theorem finish_execution (k M N source output B : ℕ) (hk : 2≤k) (hN : 0<N)
    (hOutputBefore : output+2*N≤B) (f : Polynomial ℂ) (hf0 : f.coeff 0=1)
    (s : MachineState) (hpc : s.pc=address k 6)
    (hData : PadData k M N source output B (NLATruncatedReciprocalMachine.workCapacity M N) s)
    (hNP : N≤NLATruncatedReciprocalMachine.workCapacity M N)
    (hPositive : 0<NLATruncatedReciprocalMachine.workCapacity M N)
    (hDerivativeDegree : f.derivative.degree<((NLATruncatedReciprocalMachine.workCapacity M N-1:ℕ):WithBot ℕ))
    (hDerivative : ∀ i<NLATruncatedReciprocalMachine.workCapacity M N,
      readComplex s.memory (padBase k (NLATruncatedReciprocalMachine.workCapacity M N) B) i=f.derivative.coeff i)
    (hInverse : ∀ i<NLATruncatedReciprocalMachine.workCapacity M N,
      readComplex s.memory (B+2*NLATruncatedReciprocalMachine.workCapacity M N) i=
        (inverseApprox f (Nat.clog 2 (max M N))).coeff i) :
    let P := NLATruncatedReciprocalMachine.workCapacity M N
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 10 ∧
      ticks ≤ NLAToomRootExecution.rootClock k P+14*N+32 ∧ final.indices 0=N ∧ final.indices 16=output ∧
      PadData k M N source output B P final ∧
      (∀ i<N, readComplex final.memory output i=(PowerSeries.trunc N (PowerSeries.logOf (f : ℂ⟦X⟧))).coeff i) ∧
      (∀ z, (z<output ∨ output+2*N≤z) → (z<B ∨ workspaceEnd k P B≤z) → final.memory z=s.memory z) ∧
      (∀ r, 4530≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  let P := NLATruncatedReciprocalMachine.workCapacity M N
  let K := Nat.clog 2 (max M N)
  let E := padBase k P B
  let Q := productBase k P B
  let args := prepared k 6 7 productAssignments s
  have heArgs : execute (rootProgram k) 11 s=some args :=
    setup_execution k 6 7 productAssignments (by decide) rfl s hpc
  obtain ⟨hArgQ,hArgG,hArgCount,hArgCount1,hArgA,hArgB,hArgOutput,hArgScratch⟩ :=
    product_values {s with pc := 0} hData.two (by rw [hData.capacity];exact hData.twice)
  have hQvalue : s.indices 4517+2*s.indices 4510=Q := by rw [hData.padPointer,hData.capacity];rfl
  have hGvalue : s.indices 4504+2*s.indices 4510=B+2*P := by rw [hData.workspace,hData.capacity]
  have hScratch : args.indices 18=Q+4*P := by
    change (NLANaturalIndexCode.run productAssignments {s with pc := 0}).indices 18=Q+4*P
    simpa only [hData.capacity,hData.padPointer,Q,productBase] using hArgScratch
  have hArgsMemory : args.memory=s.memory := setup_memory k 6 7 productAssignments s
  have hDataArgs : PadData k M N source output B P args :=
    PadData.transfer k M N source output B P s args hData (setup_pad_frame k 6 7 productAssignments s (Or.inl rfl))
  have hInvDegree : (inverseApprox f K).degree<(P:WithBot ℕ) := inverseApprox_degree f K
  have hDerivativeP : f.derivative.degree<(P:WithBot ℕ) := hDerivativeDegree.trans_le (by exact_mod_cast Nat.sub_le P 1)
  have hGEnd : B+4*P≤Q := (layout_order k P B).2.2.2
  have hEEnd : E+2*P=Q := rfl
  obtain ⟨tp,product,heProduct,hpcProduct,htProduct,hProduct,hmProduct,hiProduct,hrProduct⟩ :=
    product_execution k P (B+2*P) E Q hk hPositive (inverseApprox f K) f.derivative hInvDegree hDerivativeP
      (by omega) (by omega) args rfl (hArgCount.trans hData.capacity) (hArgA.trans hGvalue)
      (hArgB.trans hData.padPointer) (hArgOutput.trans hQvalue) hScratch
      (by simpa only [hArgsMemory] using hInverse) (by simpa only [hArgsMemory] using hDerivative)
  have hDataProduct : PadData k M N source output B P product :=
    PadData.transfer k M N source output B P args product hDataArgs (by intro r hLo hHi;exact hiProduct r (by omega))
  have hQProduct : product.indices 4519=Q := (hiProduct 4519 (by decide)).trans (hArgQ.trans hQvalue)
  let integralArgs := prepared k 8 9 integrationAssignments product
  have heIntegralArgs : execute (rootProgram k) 6 product=some integralArgs :=
    setup_execution k 8 9 integrationAssignments (by decide) rfl product hpcProduct
  obtain ⟨hCountArg,hSourceArg,hOutputArg⟩ := integration_values {product with pc := 0}
  have hIntegralMemory : integralArgs.memory=product.memory := setup_memory k 8 9 integrationAssignments product
  have hDataIntegral : PadData k M N source output B P integralArgs :=
    PadData.transfer k M N source output B P product integralArgs hDataProduct
      (setup_pad_frame k 8 9 integrationAssignments product (Or.inr rfl))
  have hBefore : output+2*N≤Q := by omega
  obtain ⟨ti,final,heIntegral,hpcFinal,htIntegral,hCountFinal,hCoeffs,hmIntegral,hiIntegral,hrIntegral⟩ :=
    integration_execution k N Q output (inverseApprox f K*f.derivative) hN hBefore integralArgs rfl
      (hCountArg.trans (congrArg (·-1) hDataProduct.targetCount)) (hSourceArg.trans hQProduct)
      (hOutputArg.trans hDataProduct.outputPointer)
      (by intro i hi;rw [hIntegralMemory];exact hProduct i (by omega))
  have hDataFinal : PadData k M N source output B P final :=
    PadData.transfer k M N source output B P integralArgs final hDataIntegral (by intro r hLo hHi;exact hiIntegral r (by omega))
  have hFinalOutput : final.indices 16=output :=
    (hiIntegral 16 (by decide)).trans (hOutputArg.trans hDataProduct.outputPointer)
  have hRec : ReciprocalPrecision (N-1) f (inverseApprox f K) :=
    precision_weaken (N-1) (2^K) f (inverseApprox f K) (by change N-1≤P;omega)
      (inverseApprox_precision f (by simp [hf0]) K)
  have hLog : integratePrefix (N-1) (inverseApprox f K*f.derivative)=
      PowerSeries.trunc N (PowerSeries.logOf (f : ℂ⟦X⟧)) := by
    calc
      _ = logPrefix (N-1) f (inverseApprox f K) := by
        rw [logPrefix,integratePrefix_truncate_input]
        congr 1
        exact mul_comm _ _
      _ = _ := by
        simpa only [Nat.sub_add_cancel hN] using logPrefix_eq_formal (N-1) f (inverseApprox f K) hf0 hRec
  have hTi : ti≤14*N+14 := htIntegral.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 14 (Nat.sub_le N 1)) 14)
  have hClock : 11+(tp+(6+ti))≤NLAToomRootExecution.rootClock k P+14*N+32 := by omega
  refine ⟨11+(tp+(6+ti)),final,?_,hpcFinal,hClock,hCountFinal,hFinalOutput,hDataFinal,?_,?_,?_,?_⟩
  · rw [execute_add,heArgs,Option.bind_some,execute_add,heProduct,Option.bind_some,
      execute_add,heIntegralArgs,Option.bind_some,heIntegral]
  · intro i hi
    exact (hCoeffs i hi).trans (congrArg (fun p : Polynomial ℂ => p.coeff i) hLog)
  · intro z hOut hWork
    change z<B ∨ Q+4*P+NLAToomRootExecution.scratchWords k P≤z at hWork
    have hOutsideProduct : z<Q ∨ Q+4*P+NLAToomRootExecution.scratchWords k P≤z :=
      hWork.elim (fun h => Or.inl (h.trans_le (by omega))) Or.inr
    exact (hmIntegral z hOut).trans ((congrFun hIntegralMemory z).trans
      ((hmProduct z hOutsideProduct).trans (congrFun hArgsMemory z)))
  · intro r hLo
    exact (hiIntegral r (by omega)).trans
      ((setup_high_frame k 8 9 integrationAssignments product (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) r hLo).trans
      ((hiProduct r (by omega)).trans
      (setup_high_frame k 6 7 productAssignments s (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) r hLo)))
  · intro r hLo
    exact (hrIntegral r (by omega)).trans ((congrFun (setup_registers k 8 9 integrationAssignments product) r).trans
      ((hrProduct r hLo).trans (congrFun (setup_registers k 6 7 productAssignments s) r)))

end NLAPolynomialLogFinish
