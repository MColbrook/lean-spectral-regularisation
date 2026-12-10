module

/- Attributed higher-client port of ReferenceCauchyPencilKSMatrixRootWork; original guarded
source SHA256 7b7124cc6baffb42e3f177fba0f82da058b9421680bf39f5487575ed27332396. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKSMatrixFramesWork
public import Lean.Elab.Tactic.AsAuxLemma

@[expose] public section

/- Proof packaging is adapted from Lean 4.35.0,
Lean/Elab/Tactic/AsAuxLemma.lean, copyright Lean FRO 2024, Joachim Breitner,
Apache-2.0. The single closure change zetaDelta=true preserves dependent let
values when abstracting a proof. mkAuxTheorem sends each ordinary theorem
term through the kernel; this adds no axiom or native-execution principle. -/
open Lean Meta Elab Tactic in
elab "fft_as_aux_lemma" " => " body:tacticSeq : tactic => withMainContext do
  let goal ← getMainGoal
  let rest ← Tactic.run goal (evalTactic body)
  unless rest.isEmpty do
    throwError "fft_as_aux_lemma has open goals"
  let value ← instantiateMVars (mkMVar goal)
  let proofExpr ← mkAuxTheorem (← goal.getType) value (zetaDelta := true)
  goal.assign proofExpr

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilKSMatrixRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAReferenceCauchyPencilLayout NLAFFTClientReferenceCauchyPencilKTableFrames
open NLAFFTClientReferenceCauchyPencilKTableAlgebra NLAOrdinaryRectangularProductWords
open NLAFFTClientReferenceCauchyPencilKSMatrixProgram NLAFFTClientReferenceCauchyPencilKSMatrixCalls
open NLAFFTClientReferenceCauchyPencilKSMatrixFrames

theorem callResult_memory (radix b next : Nat) (s : MachineState) :
    (callResult radix b next s).memory=s.memory := rfl

theorem callResult_indices (radix b next : Nat) (s : MachineState) :
    (callResult radix b next s).indices=s.indices := rfl

theorem callResult_reals (radix b next : Nat) (s : MachineState) :
    (callResult radix b next s).registers=s.registers := rfl

structure Output (radix n k lambda K L R B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (matrixProgram radix) ticks initial=some final
  halted : Halted (matrixProgram radix) final
  count : final.indices 0=samples n
  size : final.indices 1=k
  table : final.indices 15=productEnd n k B
  valueBase : final.indices 16=evaluationBase n k (productEnd n k B)
  frontier : final.indices 17=tableEnd radix n k B+2*samples n
  peak : final.indices 18=tableEnd radix n k B+2*samples n
  values : ∀row, row < k → ∀column, column < k → ∀j, j < samples n →
    readComplex final.memory (productEnd n k B)
      (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j)=
        (if row=column then 1 else 0)-ksValue n k lambda K L R row column j initial.memory
  products : ∀row, row < k → ∀column, column < n →
    readComplex final.memory B (row*n+column)=
      entryValue initial.memory n k K L row column
  denominators : ∀j, j < samples n →
    readComplex final.memory (p0Base n k (productEnd n k B)) j=
      (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex initial.memory lambda)).eval
        (NLAScalarCauchyExternalNodes.point (samples n) j)
  memory : ∀x, x < B ∨ tableEnd radix n k B+2*samples n≤x →
    final.memory x=initial.memory x
  indices : ∀i,48200≤ i → final.indices i=initial.indices i
  reals : ∀i,32≤ i → final.registers i=initial.registers i
  clock : ticks≤NLAFFTClientReferenceCauchyPencilKSMatrixProgram.clock radix n k

private theorem matrixProgram_of_table (radix n k lambda K L R B tk : ℕ)
    (s tab : MachineState) (hp : s.pc=0)
    (ht : NLAFFTClientReferenceCauchyPencilKTableRoot.Output radix n k lambda K L R B tk
      {s with pc:=0} tab) :
    ∃ticks final,Output radix n k lambda K L R B ticks s final := by
  let afterTable:=callResult radix 0 1 tab
  have hAfterIndex : afterTable.indices=tab.indices := by
    fft_as_aux_lemma =>
      exact (callResult_indices radix 0 1 tab)
  have hAfterReal : afterTable.registers=tab.registers := by
    fft_as_aux_lemma =>
      exact (callResult_reals radix 0 1 tab)
  have hTable : execute (matrixProgram radix) (tk+1) s=some afterTable := by
    fft_as_aux_lemma =>
      exact (execute_call radix 0 1 (NLAFFTClientReferenceCauchyPencilKTableProgram.kTableProgram radix)
          (by decide) rfl s tab (by simpa [address] using hp) tk ht.execution ht.halted)
  let args:=prepared radix 1 2 batchAssignments afterTable
  have hArgs:=batch_arguments radix (samples n) k (productEnd n k B)
    (tableEnd radix n k B) (evaluationBase n k (productEnd n k B)) afterTable
    ((congrFun hAfterIndex 0).trans ht.count) ((congrFun hAfterIndex 1).trans ht.size)
    ((congrFun hAfterIndex 15).trans ht.table) ((congrFun hAfterIndex 17).trans ht.frontier)
    ((congrFun hAfterIndex 16).trans ht.valueBase)
  have hSetup : execute (matrixProgram radix) 7 afterTable=some args := by
    fft_as_aux_lemma =>
      exact (setup_execution radix 1 2 batchAssignments (by decide) rfl afterTable rfl)
  let start : MachineState:={args with pc:=0}
  have hMemArgs : start.memory=tab.memory := by
    fft_as_aux_lemma =>
      calc
        start.memory=afterTable.memory := prepared_memory radix 1 2 batchAssignments afterTable
        _=tab.memory := callResult_memory radix 0 1 tab
  obtain ⟨tb,res,he,hBound,hh,hpc,h0,h1,h15,h16,h17,h18,hw,hm,hi,hr⟩:=
    NLAFFTClientBatchIdentityMinusRoot.batchProgram_correct (samples n) k
      (productEnd n k B) (tableEnd radix n k B) start rfl
      hArgs.1 hArgs.2.1 hArgs.2.2.1 hArgs.2.2.2.1 (tableEnd_gap radix n k B)
  let done:=callResult radix 2 3 res
  have hDoneIndex : done.indices=res.indices := by
    fft_as_aux_lemma =>
      exact (callResult_indices radix 2 3 res)
  have hDoneReal : done.registers=res.registers := by
    fft_as_aux_lemma =>
      exact (callResult_reals radix 2 3 res)
  have hBatch : execute (matrixProgram radix) (tb+1) args=some done := by
    fft_as_aux_lemma =>
      exact (execute_call radix 2 3 NLAFFTClientBatchIdentityMinusProgram.batchProgram
          (by decide) rfl args res (prepared_pc radix 1 2 batchAssignments afterTable) tb he hh)
  have hE : done.indices 48100=evaluationBase n k (productEnd n k B) := by
    fft_as_aux_lemma =>
      exact ((congrFun hDoneIndex 48100).trans ((hi 48100 (by decide)).trans hArgs.2.2.2.2.1))
  have hZero : done.indices 48190=0 := by
    fft_as_aux_lemma =>
      exact ((congrFun hDoneIndex 48190).trans ((hi 48190 (by decide)).trans hArgs.2.2.2.2.2))
  let final:=prepared radix 3 4 returnAssignments done
  have hReturn : execute (matrixProgram radix) 2 done=some final := by
    fft_as_aux_lemma =>
      exact (setup_execution radix 3 4 returnAssignments (by decide) rfl done rfl)
  have hRet:=return_indices radix _ done hE hZero
  have hMemDone : done.memory=res.memory := by
    fft_as_aux_lemma =>
      exact (callResult_memory radix 2 3 res)
  have hMemFinal : final.memory=res.memory := by
    fft_as_aux_lemma =>
      exact ((prepared_memory radix 3 4 returnAssignments done).trans hMemDone)
  have hAT : productEnd n k B≤tableEnd radix n k B:= by
    fft_as_aux_lemma =>
      exact (tableEnd_ge_productEnd radix n k B)
  have hBT : B≤productEnd n k B:= by
    fft_as_aux_lemma =>
      exact (productEnd_ge n k B)
  have hTableSpan : productEnd n k B+2*samples n*k*k≤tableEnd radix n k B := by
    fft_as_aux_lemma =>
      have hGap:=tableEnd_gap radix n k B
      nlinarith [Nat.zero_le (k*k)]
  have hPrefix : ∀x,x < productEnd n k B → res.memory x=tab.memory x := by
    fft_as_aux_lemma =>
      intro x hx
      exact (hm x ⟨Or.inl hx,Or.inl (by omega)⟩).trans (congrFun hMemArgs x)
  refine ⟨tk+tb+11,final,?_,program_halted radix final
      (prepared_pc radix 3 4 returnAssignments done),
    (hRet.2 0 (by decide)).trans ((congrFun hDoneIndex 0).trans h0),(hRet.2 1 (by decide)).trans ((congrFun hDoneIndex 1).trans h1),
    (hRet.2 15 (by decide)).trans ((congrFun hDoneIndex 15).trans h15),hRet.1,
    (hRet.2 17 (by decide)).trans ((congrFun hDoneIndex 17).trans h17),(hRet.2 18 (by decide)).trans ((congrFun hDoneIndex 18).trans h18),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · fft_as_aux_lemma =>
      rw [show tk+tb+11=(tk+1)+(7+((tb+1)+2)) by omega,
        execute_add,hTable,Option.bind_some,execute_add,hSetup,Option.bind_some,
        execute_add,hBatch,Option.bind_some]
      exact hReturn
  · fft_as_aux_lemma =>
      intro row hrow col hcol j hj
      rw [hMemFinal,hw row hrow col hcol j hj,hMemArgs,ht.values row hrow col hcol j hj]
  · fft_as_aux_lemma =>
      intro row hrow col hcol
      rw [hMemFinal]
      exact (read_prefix _ _ (productEnd n k B) B (row*n+col) hPrefix
        (by simpa [productEnd] using right_end B n k row col hrow hcol)).trans
          (ht.products row hrow col hcol)
  · fft_as_aux_lemma =>
      intro j hj
      rw [hMemFinal]
      have hp0:=p0_preserved n k (productEnd n k B) (tableEnd radix n k B)
        res.memory start.memory (p0End_before_tableEnd radix n k B) hm j hj
      rw [hp0,hMemArgs]
      exact ht.denominators j hj
  · fft_as_aux_lemma =>
      intro x hx
      rw [hMemFinal]
      have hxBoth : (x < productEnd n k B ∨ productEnd n k B+2*samples n*k*k≤x) ∧
          (x < tableEnd radix n k B ∨ tableEnd radix n k B+2*samples n≤x) := by
        rcases hx with hb|ha
        · exact ⟨Or.inl (by omega),Or.inl (by omega)⟩
        · exact ⟨Or.inr (by omega),Or.inr ha⟩
      have hxOld : x < B ∨ tableEnd radix n k B≤x := by omega
      exact (hm x hxBoth).trans ((congrFun hMemArgs x).trans (ht.memory x hxOld))
  · fft_as_aux_lemma =>
      intro i hri
      exact (setting_high radix 3 4 returnAssignments done (Or.inr rfl) i hri).trans
        ((congrFun hDoneIndex i).trans ((hi i (by omega)).trans
          ((setting_high radix 1 2 batchAssignments afterTable (Or.inl rfl) i hri).trans
            ((congrFun hAfterIndex i).trans (ht.indices i (by omega))))))
  · fft_as_aux_lemma =>
      intro i hri
      exact (congrFun (prepared_reals radix 3 4 returnAssignments done) i).trans
        ((congrFun hDoneReal i).trans ((hr i hri).trans
          ((congrFun (prepared_reals radix 1 2 batchAssignments afterTable) i).trans
            ((congrFun hAfterReal i).trans (ht.reals i hri)))))
  · fft_as_aux_lemma =>
      have htk:=ht.clock
      unfold NLAFFTClientReferenceCauchyPencilKSMatrixProgram.clock
      omega
  

theorem matrixProgram_correct (radix n k lambda K L R B : ℕ) (hRadix : 32≤radix)
    (s : MachineState) (hp : s.pc=0)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hLambda : lambda+2*n≤B) (hKs : K+2*k*k≤B)
    (hLs : L+2*k*n≤B) (hRs : R+2*n*k≤B)
    (hNorm : ∀i, i < n → ‖readComplex s.memory lambda i‖≤2) :
    ∃ticks final,Output radix n k lambda K L R B ticks s final := by
  obtain ⟨tk,tab,ht⟩:=NLAFFTClientReferenceCauchyPencilKTableRoot.kTableProgram_correct
    radix n k lambda K L R B hRadix {s with pc:=0} rfl hn hk hlambda hK hL hR hB
    hLambda hKs hLs hRs hNorm
  exact matrixProgram_of_table radix n k lambda K L R B tk s tab hp ht

end NLAFFTClientReferenceCauchyPencilKSMatrixRoot
