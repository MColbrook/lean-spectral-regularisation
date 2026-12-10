module


public import SpectralRegularisation.Implementation.RootAssemblyPrivateReturnDecodeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblySingleton
open DeterministicSpectralRegularisation Matrix

/-- At order one, the input entry already occupies the output eigenvalue
slot. The remaining six real words contain zero perturbation and two
copies of the identity. -/
def singleton : Program :=
  [.literal 0 0 1,.literal 1 1 2,.indexLiteral 3 0 3,.write 3 0 4,
   .indexLiteral 3 1 5,.write 3 0 6,.indexLiteral 3 4 7,.write 3 1 8,
   .indexLiteral 3 5 9,.write 3 0 10,.indexLiteral 3 6 11,.write 3 1 12,
   .indexLiteral 3 7 13,.write 3 0 14,.halt]

def saved (s : MachineState) : MachineState where
  pc := 14
  registers := Function.update (Function.update s.registers 0 0) 1 1
  indices := Function.update s.indices 3 7
  memory := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update s.memory 0 0) 1 0) 4 1) 5 0) 6 1) 7 0

theorem checked (A : CMatrix 1) (δ : ℝ) :
    let s:=initialState 1 A δ
    let o:=decodeOutput 1 (saved s).memory
    execute singleton 14 s=some (saved s) ∧ Halted singleton (saved s) ∧
    o.perturbation=0 ∧ o.eigenbasis=1 ∧ o.inverseEigenbasis=1 ∧
    (∀ i,o.eigenvalues i=A 0 0) ∧ Function.Injective o.eigenvalues ∧
    A+o.perturbation=o.eigenbasis*diagonal o.eigenvalues*o.inverseEigenbasis := by
  intro s o
  have execution : execute singleton 14 s=some (saved s) := by
    simp [execute,step,singleton,s,saved,initialState,Function.update,MachineState.mk.injEq]
  have zero : o.perturbation=0 := by
    ext i j : 1
    fin_cases i;fin_cases j
    apply Complex.ext <;> norm_num [o,decodeOutput,saved,readComplex,Function.update_apply]
  have X : o.eigenbasis=1 := by
    ext i j : 1
    fin_cases i;fin_cases j
    apply Complex.ext <;> norm_num [o,decodeOutput,saved,readComplex,Function.update_apply]
  have W : o.inverseEigenbasis=1 := by
    ext i j : 1
    fin_cases i;fin_cases j
    apply Complex.ext <;> norm_num [o,decodeOutput,saved,readComplex,Function.update_apply]
  have eigen (i : Fin 1) : o.eigenvalues i=A 0 0 := by
    fin_cases i
    apply Complex.ext <;> norm_num [o,decodeOutput,saved,s,initialState,readComplex,Function.update_apply,Fin.sum_univ_one]
  refine ⟨execution,rfl,zero,X,W,eigen,fun i j _=>Subsingleton.elim i j,?_⟩
  rw [zero,X,W,add_zero,one_mul,mul_one]
  ext i j : 1
  fin_cases i;fin_cases j
  simpa using (eigen 0).symm

end NLARootAssemblySingleton
end
