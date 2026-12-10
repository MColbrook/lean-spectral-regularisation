module

public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryTableKernelsWork
public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryWordsWork

@[expose] public section

/-! One negative vector supplies the signed rank-one displacement of Lᵀ.
The matrix transpose here is ordinary even for complex nodes. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralInverse
open Matrix DeterministicSpectralRegularisation NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct
  NLAFFTClientCauchyDenseCanonicalData NLAStructuredCorrection

theorem transposed_cauchy_displacement {n : ℕ} (a l : Fin n → ℂ) (apart : ∀ i j, a i≠l j) :
    diagonal l*(cauchyArray a l).transpose-(cauchyArray a l).transpose*diagonal a=
      (-onesColumn n)*onesRow n := by
  have tr:=congrArg Matrix.transpose (cauchyArray_displacement a l apart)
  have ht : (cauchyArray a l).transpose*diagonal a-diagonal l*(cauchyArray a l).transpose=
      onesColumn n*onesRow n := by
    have rc : (onesRow n).transpose=onesColumn n := rfl
    have cr : (onesColumn n).transpose=onesRow n := rfl
    simpa only [rc,cr,Matrix.transpose_sub,Matrix.transpose_mul,Matrix.diagonal_transpose] using tr
  have hn:=congrArg Neg.neg ht
  simpa only [neg_sub,Matrix.neg_mul] using hn

theorem negative_ones (n dest : ℕ) (s : MachineState) (pc : s.pc=0)
    (hn : bank s 0=n) (dst : bank s 31=dest) :
    ∃ ticks f,TableRun (tableProgram 0 0 31 (-1) NLAComplexConstantFill.fillProgram)
      (13+(6*n+4)) dest (dest+2*n) s f ticks ∧ rawMatrix f.memory dest n 1= -onesColumn n := by
  obtain ⟨c,ex,hc,cfg⟩:=configure 0 0 31 (-1) s pc
  have val : (⟨c.registers 8,c.registers 9⟩ : ℂ)= -1 := by
    apply Complex.ext <;> simp [cfg.real_part,cfg.imag_part]
  obtain ⟨f,ef,hf,_,w,m,idx,reg,_⟩:=NLAComplexConstantFill.fillProgram_correct n dest (-1)
    {c with pc:=0} rfl (cfg.count_eq.trans hn) (cfg.fill_eq.trans dst) val
  refine ⟨_,_,finish_table _ ex hc cfg ef hf le_rfl m (fun i hi=>idx i (by omega))
    (fun i _=>congrFun reg i),?_⟩
  change rawMatrix f.memory dest n 1=_
  apply Matrix.ext
  intro i j
  have hj : j.val=0 := by have:=j.isLt;omega
  simpa only [rawMatrix,onesColumn,Matrix.neg_apply,hj,Nat.mul_one,Nat.add_zero] using w i.val i.isLt

end NLARootGeneralInverse
end
