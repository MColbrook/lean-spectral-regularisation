module


public import SpectralRegularisation.Implementation.RootAssemblyReturnedChildOutputWork
public import SpectralRegularisation.Implementation.RootAssemblySingletonLiteralWork
public import SpectralRegularisation.Implementation.RootAssemblyPositiveOrderForkWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPrivateReturn
open DeterministicSpectralRegularisation Matrix NLARootAssemblyFirstPublicOutput NLARootAssemblyOrderFork
 NLARootAssemblySingleton
open scoped Matrix.Norms.L2Operator

/-- A positive-dimensional child, including a scalar, has a fixed
literal-entry algorithm which writes an exact checked eigensystem.
The positive-gap statement applies to dimensions with two distinct
spectral labels. -/
theorem admissible_child :
    ∃ (code : Program) (K : ℝ),0<K ∧
    ∀ (d : ℕ) (X : CMatrix d) (δ : ℝ),0<d → ‖X‖≤1 → 0<δ → δ<1/2 →
    ∃ (u : ℕ) (out : MachineState),execute code u (initialState d X δ)=some out ∧ Halted code out ∧
      (d=1 → u=17) ∧ (2≤d → (u:ℝ)≤3+K*(d:ℝ)^3*(Real.log ((d:ℝ)/δ))^12) ∧
      Eigensystem X δ (decodeOutput d out.memory) ∧
      (2≤d → 0<spectralGap (X+(decodeOutput d out.memory).perturbation)) := by
  obtain ⟨pre,suf,K,D,hK,_,all⟩:=actual_output
  let large:=combined pre suf
  refine ⟨branch singleton large,K,hK,?_⟩
  intro d X δ pos nx hδ hh
  by_cases sm : d=1
  · subst d
    let s:=initialState 1 X δ
    have read:=checked X δ
    obtain ⟨ex,hl,zero,basis,inv,_,inj,factor⟩:=read
    have fork:=for_small singleton large (s:=s) (f:=saved s) rfl (by change 1<2;decide)
      (by simp [s,initialState]) ex hl
    have data : Eigensystem X δ (decodeOutput 1 (saved s).memory):=by
      refine ⟨?_,inj,?_,?_,factor⟩
      · rw [zero,norm_zero];positivity
      · rw [basis,inv,one_mul]
      · rw [basis,inv,one_mul]
    exact ⟨17,_,fork.1,fork.2,fun _=>rfl,fun h=>by omega,data,fun h=>by omega⟩
  · have hd : 2≤d:=by omega
    obtain ⟨u,v,ready,last,_,_,_,_,ex,hl,_,clock,norm,inj,xw,wx,eig,gap,_⟩:=all d hd X nx δ hδ hh
    have fork:=for_large singleton large (s:=initialState d X δ) rfl (by simpa [initialState] using hd)
      (by simp [initialState]) ex hl
    refine ⟨_,_,fork.1,fork.2,fun h=>False.elim (sm h),?_,⟨norm,inj,xw,wx,eig⟩,fun _=>gap⟩
    intro _
    push_cast
    push_cast at clock
    linarith only [clock]

end NLARootAssemblyPrivateReturn
end
