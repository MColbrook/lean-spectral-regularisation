module


public import SpectralRegularisation.Implementation.RootAssemblyBasisFileCoreWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisFile
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

/-- A charged file operation from this specific physical state. The state
form allows the nonzero-divisor hypothesis to be discharged between steps. -/
def From (n base:ℕ) (P:Program) (budget:ℕ) (s:MachineState) (M:File n):Prop:=
  ∃ t f,execute P t {s with pc:=0}=some f ∧ Halted P f ∧ t≤budget ∧
    contents n base f=M ∧ (∀ z,External n base z → f.memory z=s.memory z) ∧
    (∀ i,60600≤ i → f.indices i=s.indices i) ∧ (∀ i,210≤ i → f.registers i=s.registers i)

theorem from_runs {n base cap:ℕ} {P:Program} {A:File n→File n} (r:Runs n base P cap A)
    (s:MachineState) (l:Layout n base s):From n base P cap s (A (contents n base s)):=r s l

theorem then_from {n base v w:ℕ} {P Q:Program} {s:MachineState} {M N:File n} (l:Layout n base s)
    (one:From n base P v s M) (two:∀ g:MachineState,Layout n base g → contents n base g=M → From n base Q w g N):
    From n base (sequenceProgram P Q) (v+1+w) s N:=by
  obtain ⟨t,g,ex,hg,ct,value,external,idx,reg⟩:=one
  have cfg:Layout n base g:=⟨(idx _ (by decide)).trans l.dimension,fun i=>(idx _ (by dsimp [key]; omega)).trans (l.pointers i)⟩
  obtain ⟨u,f,ey,hf,cu,last,ext2,id2,re2⟩:=two g cfg value
  have both:=execute_sequence _ _ {s with pc:=0} g f _ _ ex hg ey
  exact ⟨_,_,both,halted_sequence _ _ _ hf,by omega,last,fun z hz=>(ext2 z hz).trans (external z hz),
    fun i hi=>(id2 i hi).trans (idx i hi),fun i hi=>(re2 i hi).trans (reg i hi)⟩

end NLARootAssemblyBasisFile
end
