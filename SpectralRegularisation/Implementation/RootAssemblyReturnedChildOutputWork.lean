module


public import SpectralRegularisation.Implementation.RootAssemblyPrivateCallReturnWork
public import SpectralRegularisation.Implementation.RootAssemblyFirstPublicOutputWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPrivateReturn
open DeterministicSpectralRegularisation Matrix NLARootAssemblyPrivateArena NLARootAssemblyFirstPublicOutput
open scoped Matrix.Norms.L2Operator

structure Eigensystem {d : ℕ} (X : CMatrix d) (δ : ℝ) (o : Output d) : Prop where
  perturbation : ‖o.perturbation‖<δ/4
  simple : Function.Injective o.eigenvalues
  rightInverse : o.eigenbasis*o.inverseEigenbasis=1
  leftInverse : o.inverseEigenbasis*o.eigenbasis=1
  factorization : X+o.perturbation=o.eigenbasis*diagonal o.eigenvalues*o.inverseEigenbasis

def response (l : Fin 4) (a d : ℕ) (f : MachineState) : Output d :=
  decodeOutput d (fun i=>f.memory (a+l.val+4*(f.indices (bank l 150100)+i)))

/-- The non-scalar child uses the already checked uniform six-clause
program. Its postcondition is read from the newly installed parent
packet. This interface exports the eigensystem and its positive spectral gap. -/
theorem realizable_child_output :
    ∃ (code : Program) (K : ℝ),0<K ∧
    ∀ (l k : Fin 4),l≠k → ∀ (a d : ℕ) (X : CMatrix d) (δ : ℝ) (phy : MachineState),
     2≤d → ‖X‖≤1 → 0<δ → δ<1/2 → phy.indices (bank l 150083)=d →
     Sim k (a+k.val) phy.memory (initialState d X δ) {phy with pc:=0} →
     ∃ (u : ℕ) (f : MachineState),
       execute (callAndReturn l k code) (3*u+1+(6*words d+21)) {phy with pc:=0}=some f ∧
       Halted (callAndReturn l k code) f ∧ (u:ℝ)≤K*(d:ℝ)^3*(Real.log ((d:ℝ)/δ))^12 ∧
       f.indices 0=a+l.val ∧ f.indices 2=4 ∧ f.indices (bank l 150100)=phy.indices (bank l 31) ∧
       f.indices (bank l 31)=phy.indices (bank l 31)+words d ∧
       Eigensystem X δ (response l a d f) ∧ 0<spectralGap (X+(response l a d f).perturbation) ∧
       (∀ i,i<phy.indices (bank l 31) → f.memory (a+l.val+4*i)=phy.memory (a+l.val+4*i)) ∧
       (∀ i,i≠31 → i≠150100 → f.indices (bank l i)=phy.indices (bank l i)) ∧
       (∀ i,f.registers (bank l i)=phy.registers (bank l i)) := by
  obtain ⟨pre,suf,K,D,hK,_,all⟩:=actual_output
  refine ⟨combined pre suf,K,hK,?_⟩
  intro l k ne a d X δ phy hd hX hδ hh dim sim
  obtain ⟨u,v,ready,last,_,_,_,_,exec,halt,_,clock,norm,inj,xw,wx,eig,gap,_⟩:=all d hd X hX δ hδ hh
  obtain ⟨f,ef,hf,off,st,where_,fr,eq,pm,pi,pr⟩:=call_return l k ne a d _ _ phy _ _ sim dim exec halt
  have data : Eigensystem X δ (response l a d f):=by
    unfold response;rw [eq];exact ⟨norm,inj,xw,wx,eig⟩
  refine ⟨_,f,ef,hf,clock,off,st,where_,fr,data,?_,pm,pi,pr⟩
  unfold response;rw [eq];exact gap

end NLARootAssemblyPrivateReturn
end
