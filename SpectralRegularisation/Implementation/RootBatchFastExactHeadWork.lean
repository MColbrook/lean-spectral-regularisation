module

public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryProductWork
public import SpectralRegularisation.Implementation.FFTClientCauchyWholeLogClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace NLARootBatch.ExactHead
open Matrix DeterministicSpectralRegularisation NLARootGeneralAuxiliaryProduct NLAFFTClientCauchyDenseCanonicalData
  NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseTailData
def coordinates {n w:ℕ} (poles targets:Fin n→ℂ) (A:Matrix (Fin n) (Fin w) ℂ) (C:Matrix (Fin w) (Fin n) ℂ):CMatrix n:=
  fun i j=>(A*C) i j/(targets j-poles i)
def headRows {n:ℕ} (R:CMatrix n) (d:ℕ) (fit:d≤n):Matrix (Fin d) (Fin n) ℂ:=fun i j=>R ⟨i.val,i.isLt.trans_le fit⟩ j
theorem transposed_displacement {n w:ℕ} (poles targets:Fin n→ℂ) (apart:∀ j i,targets j≠poles i)
    (A:Matrix (Fin n) (Fin w) ℂ) (C:Matrix (Fin w) (Fin n) ℂ):
    diagonal targets*(coordinates poles targets A C).transpose-(coordinates poles targets A C).transpose*diagonal poles=C.transpose*A.transpose:=by
  rw [←Matrix.transpose_mul]
  ext j i
  simp only [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.transpose_apply,coordinates]
  have ne:=sub_ne_zero.mpr (apart j i)
  field_simp [ne]
/-- Transposed Cauchy multiplication reads the actual d right hand sides at once, with original target order in the rows. -/
theorem physical_exact_head {q Rk n w d:ℕ} (sch:NLAFixedRankMatrix.Scheme q Rk) (hq:2≤q)
    (poles targets:Fin n→ℂ) (A:Matrix (Fin n) (Fin w) ℂ) (C:Matrix (Fin w) (Fin n) ℂ) (R:CMatrix n)
    (valid:d≤n) (pi:Function.Injective poles) (ti:Function.Injective targets) (apart:∀ j i,targets j≠poles i)
    (t:MachineState) (pc:t.pc=0) (a b u v rhs out base:ℕ) (args:Args n w d a b u v rhs out base t)
    (live:NLACauchyDenseDomain.SourcesBefore n w d a b u v rhs out base)
    (ta:vectorWords n t.memory a=targets) (la:vectorWords n t.memory b=poles)
    (left:rawMatrix t.memory u n w=C.transpose) (right:rawMatrix t.memory v w n=A.transpose)
    (dense:rawMatrix t.memory rhs n d=(headRows R d valid).transpose):
    ∃ ticks f,execute (wholeProgram 32 sch) ticks t=some f ∧ Halted (wholeProgram 32 sch) f ∧
      ticks≤wholeClock 32 q Rk n w d base ∧ Post n w d a b u v rhs out base t f ∧
      ∀ (j:Fin n) (i:Fin d),NLAPolynomialDegree.readComplex f.memory out (j.val*d+i.val)=(R*coordinates poles targets A C) ⟨i.val,i.isLt.trans_le valid⟩ j:=by
  obtain ⟨ticks,f,data⟩:=product_stage sch hq t pc args live targets poles ta la ti pi apart
    (coordinates poles targets A C).transpose (by rw [left,right];exact transposed_displacement poles targets apart A C)
  refine ⟨ticks,f,data.execution,data.halted,data.clock,data.data,?_⟩
  intro j i
  change rawMatrix f.memory out n d j i=_
  rw [data.product,dense,←Matrix.transpose_mul]
  rfl
theorem uniform_fast_head_clock : ∃ q Rk:ℕ,∃ sch:NLAFixedRankMatrix.Scheme q Rk,∃ K:ℝ,2≤q ∧ 0<K ∧
    ∀ n w d base:ℕ,0<n → w≤16*n → (wholeClock 32 q Rk n w d base:ℝ)≤ K*(NLAFFTClientBatchedCoreArbitraryLogScale.logSix n*(n:ℝ)*
      ((max (max 1 w) d:ℕ):ℝ)*(1+((max 1 w:ℕ):ℝ)^(19/50:ℝ))) :=by
  obtain ⟨q,Rk,sch,K,hq,_,_,pos,bound⟩:=NLAFFTClientCauchyWholeLogClock.exists_uniform_clock
  exact ⟨q,Rk,sch,K,hq,pos,bound⟩
end NLARootBatch.ExactHead
end
