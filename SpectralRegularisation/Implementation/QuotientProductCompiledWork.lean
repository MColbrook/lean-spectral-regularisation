module

public import SpectralRegularisation.Implementation.QuotientProductWrapperWork
public import SpectralRegularisation.Implementation.RootProductWrapperRegisterBoundWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductCompiled
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientProductWrapperProgram NLAQuotientProductWrapperPositive
open NLAQuotientProductWrapperGeometry NLAQuotientProductWrapperRuntime
open NLAQuotientProductWrapperEffects NLAQuotientProductWrapper
open NLARootNaturalRegisterCompiler NLARootProductRegisterCertificate

theorem inverse_fixed_index (σ : Equiv.Perm ℕ) (s : MachineState) (i : ℕ) (hi : σ i=i) :
    (renameState σ.symm s).indices i=s.indices i := by
 change s.indices (σ i)=s.indices i
 rw [hi]

theorem compiled_nonempty : 0<compiledProgram.length := by
 change 0<(renameProgram registerPermutation wrapperProgram).length
 rw [renameProgram_length,program_length]
 omega

theorem renamed_correct (σ : Equiv.Perm ℕ)
    (hABI : ∀i,i∈[0,1,15,16,17,18] → σ i=i)
    (hBound : ∀d∈naturalWrites wrapperProgram,σ d<1024) (P a b out : ℕ) (p q : Polynomial ℂ) (s : MachineState)
    (hp : p.degree<(P:WithBot ℕ)) (hq : q.degree<(P:WithBot ℕ))
    (hA : Separated P a out) (hB : Separated P b out)
    (hpc : s.pc=0) (hP : s.indices 0=P) (ha : s.indices 15=a)
    (hb : s.indices 16=b) (ho : s.indices 17=out)
    (hwA : ∀i,i<P → readComplex s.memory a i=p.coeff i)
    (hwB : ∀i,i<P → readComplex s.memory b i=q.coeff i) :
    ∃ticks f,execute (renameProgram σ wrapperProgram) ticks s=some f ∧ Halted (renameProgram σ wrapperProgram) f ∧
      f.pc=(renameProgram σ wrapperProgram).length-1 ∧ Result P out p q s f ∧
      (∀i,1024 ≤ i → f.indices i=s.indices i) ∧ ticks≤clock P := by
 let u:=renameState σ.symm s
 have h0 : u.indices 0=P := (inverse_fixed_index σ s 0 (hABI 0 (by simp))).trans hP
 have h15 : u.indices 15=a := (inverse_fixed_index σ s 15 (hABI 15 (by simp))).trans ha
 have h16 : u.indices 16=b := (inverse_fixed_index σ s 16 (hABI 16 (by simp))).trans hb
 have h17 : u.indices 17=out := (inverse_fixed_index σ s 17 (hABI 17 (by simp))).trans ho
 obtain ⟨ticks,z,he,hh,hpcz,hr,hclock⟩:=
  wrapperProgram_correct P a b out p q u hp hq hA hB hpc h0 h15 h16 h17 hwA hwB
 let f:=renameState σ z
 have hec : execute (renameProgram σ wrapperProgram) ticks s=some f := by
  change execute (renameProgram σ wrapperProgram) ticks s=some f
  rw [execute_from_renamed_initial,he]
  rfl
 have hhc : Halted (renameProgram σ wrapperProgram) f := rename_halted σ wrapperProgram z hh
 have hfpc : f.pc=(renameProgram σ wrapperProgram).length-1 := by
  change z.pc=(renameProgram σ wrapperProgram).length-1
  rw [renameProgram_length]
  exact hpcz
 have hframe : ∀i,1024 ≤ i → f.indices i=s.indices i :=
  renamed_index_frame σ wrapperProgram 1024 hBound ticks s f hec
 refine ⟨ticks,f,hec,hhc,hfpc,?_,hframe,hclock⟩
 constructor
 · change (renameState σ z).indices 0=2*P ∧
     (renameState σ z).indices 15=out ∧
     (renameState σ z).indices 16=workspaceEnd P out ∧
     (renameState σ z).indices 17=workspaceEnd P out ∧
     (renameState σ z).indices 18=workspaceEnd P out
   rw [renameState_fixed_index σ z 0 (hABI 0 (by simp)),renameState_fixed_index σ z 15 (hABI 15 (by simp)),renameState_fixed_index σ z 16 (hABI 16 (by simp)),
    renameState_fixed_index σ z 17 (hABI 17 (by simp)),renameState_fixed_index σ z 18 (hABI 18 (by simp))]
   exact hr.metadata
 · exact hr.values
 · constructor
   · exact hr.effect.memory
   · intro i hi
     exact hframe i (by omega)
   · exact hr.effect.reals

theorem compiled_correct (P a b out : ℕ) (p q : Polynomial ℂ) (s : MachineState)
    (hp : p.degree<(P:WithBot ℕ)) (hq : q.degree<(P:WithBot ℕ))
    (hA : Separated P a out) (hB : Separated P b out)
    (hpc : s.pc=0) (hP : s.indices 0=P) (ha : s.indices 15=a)
    (hb : s.indices 16=b) (ho : s.indices 17=out)
    (hwA : ∀i,i<P → readComplex s.memory a i=p.coeff i)
    (hwB : ∀i,i<P → readComplex s.memory b i=q.coeff i) :
    ∃ticks f,execute compiledProgram ticks s=some f ∧ Halted compiledProgram f ∧
      f.pc=compiledProgram.length-1 ∧ Result P out p q s f ∧
      (∀i,1024 ≤ i → f.indices i=s.indices i) ∧ ticks≤clock P := by
 unfold compiledProgram
 exact renamed_correct registerPermutation permutation_fixes_abi wrapper_write_bound
  P a b out p q s hp hq hA hB hpc hP ha hb ho hwA hwB

end NLAQuotientProductCompiled
