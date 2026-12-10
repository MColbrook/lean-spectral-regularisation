module

public import SpectralRegularisation.Implementation.PolynomialExpControlWork
public import SpectralRegularisation.Implementation.PolynomialExpLayoutWork

@[expose] public section

noncomputable section
namespace NLAPolynomialExpPrimitiveCalls
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial NLANewtonReciprocal
open NLAPolynomialExpProgram

theorem pad_execution (k b next P m source output : ℕ) (hb : b<28)
    (hBlock : block k b=call k b next NLAPolynomialPadCopy.padCopyProgram)
    (p : Polynomial ℂ) (hmP : m≤P)
    (hSeparate : output+2*P≤source ∨ source+2*m≤output)
    (s : MachineState) (hpc : s.pc=address k b) (hP : s.indices 0=P) (hM : s.indices 1=m)
    (hSource : s.indices 16=source) (hOutput : s.indices 17=output)
    (hWords : ∀ i<m, readComplex s.memory source i=p.coeff i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k next ∧
      ticks ≤ 19*P+28 ∧ final.indices 0=P ∧
      (∀ i<P, readComplex final.memory output i=(truncate m p).coeff i) ∧
      (∀ z, z<output ∨ output+2*P≤z → final.memory z=s.memory z) ∧
      (∀ r, 34≤r → final.indices r=s.indices r) ∧ (∀ r, 1≤r → final.registers r=s.registers r) := by
  obtain ⟨ticks,result,he,hh,hp,hOut,ht⟩ :=
    NLAPolynomialPadCopy.padCopyProgram_correct P m source output p hmP (Or.inr hSeparate)
      {s with pc := 0} rfl hP hM hSource hOutput hWords
  exact ⟨ticks+1,callResult k b next result,
    execute_call k b next NLAPolynomialPadCopy.padCopyProgram hb hBlock s result hpc ticks he hh,
    rfl,by omega,hOut.count,hOut.coefficients,hOut.memory,hOut.indices,hOut.registers⟩

theorem zero_execution (k P base : ℕ) (s : MachineState) (hpc : s.pc=address k 6)
    (hP : s.indices 0=2*P) (hBase : s.indices 16=base) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 7 ∧
      ticks≤8*P+6 ∧ (∀ i<P, readComplex final.memory base i=(0 : Polynomial ℂ).coeff i) ∧
      (∀ z, z<base ∨ base+2*P≤z → final.memory z=s.memory z) ∧
      (∀ r, 4≤r → final.indices r=s.indices r) ∧ (∀ r, 1≤r → final.registers r=s.registers r) := by
  obtain ⟨ticks,result,he,hh,hp,hw,hm,hCount,hi,hr,ht⟩ :=
    NLAZeroWordArray.zeroProgram_correct (2*P) base {s with pc := 0} rfl hP hBase
  refine ⟨ticks+1,callResult k 6 7 result,
    execute_call k 6 7 NLAZeroWordArray.zeroProgram (by decide) rfl s result hpc ticks he hh,
    rfl,by omega,?_,hm,hi,hr⟩
  intro i hi'
  change readComplex result.memory base i=(0 : Polynomial ℂ).coeff i
  have hRe := hw (2*i) (by omega)
  have hIm := hw (2*i+1) (by omega)
  apply Complex.ext <;> simp [readComplex,coeff_zero,hRe,show base+2*i+1=base+(2*i+1) by omega,hIm]

theorem increment_execution (k b next P base : ℕ) (hb : b<28)
    (hBlock : block k b=call k b next NLAPolynomialConstantIncrement.incrementProgram)
    (hP : 0<P) (p : Polynomial ℂ) (s : MachineState) (hpc : s.pc=address k b)
    (hBase : s.indices 15=base) (hWords : ∀ i<P, readComplex s.memory base i=p.coeff i) :
    ∃ final, execute (rootProgram k) 5 s=some final ∧ final.pc=address k next ∧
      (∀ i<P, readComplex final.memory base i=(p+1).coeff i) ∧
      (∀ z, z≠base → final.memory z=s.memory z) ∧ final.indices=s.indices ∧
      (∀ r, 2≤r → final.registers r=s.registers r) := by
  obtain ⟨result,he,hh,hp,hw,hm,hi,hr⟩ :=
    NLAPolynomialConstantIncrement.incrementProgram_correct P base hP p {s with pc := 0} rfl hBase hWords
  exact ⟨callResult k b next result,
    execute_call k b next NLAPolynomialConstantIncrement.incrementProgram hb hBlock s result hpc 4 he hh,
    rfl,hw,hm,hi,hr⟩

theorem correction_execution (k P base : ℕ) (p : Polynomial ℂ) (s : MachineState)
    (hpc : s.pc=address k 18) (hP : s.indices 0=P) (hBase : s.indices 15=base)
    (hWords : ∀ i<P, readComplex s.memory base i=p.coeff i) :
    ∃ final, execute (rootProgram k) (NLANewtonCorrectionMachine.correctionWork P+1) s=some final ∧
      final.pc=address k 19 ∧ (∀ i<P, readComplex final.memory base i=(truncate P (2-p)).coeff i) ∧
      (∀ z, z<base ∨ base+2*P≤z → final.memory z=s.memory z) ∧
      (∀ r, 7≤r → final.indices r=s.indices r) ∧ (∀ r, 9≤r → final.registers r=s.registers r) := by
  obtain ⟨result,he,hh,hp,hOut⟩ :=
    NLANewtonCorrectionMachine.correctionProgram_correct P base p {s with pc := 0} rfl hP hBase hWords
  have hTrace := execute_call k 18 19 NLANewtonCorrectionMachine.correctionProgram (by decide) rfl s result hpc
      (NLANewtonCorrectionMachine.correctionWork P) he hh
  refine ⟨callResult k 18 19 result,hTrace,rfl,?_,?_,?_,?_⟩
  · simpa only [callResult,NLAToomDFSController.jumpState,relocateState] using hOut.coefficients
  ·
    change ∀ z, z<base ∨ base+2*P≤z → result.memory z=s.memory z
    exact hOut.memory
  ·
    change ∀ r, 7≤r → result.indices r=s.indices r
    exact hOut.indices
  ·
    change ∀ r, 9≤r → result.registers r=s.registers r
    exact hOut.registers

end NLAPolynomialExpPrimitiveCalls
