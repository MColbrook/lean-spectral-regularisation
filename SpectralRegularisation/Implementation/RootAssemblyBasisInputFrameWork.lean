module


public import SpectralRegularisation.Implementation.RootAssemblyBasisFileFromWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisFile
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

/-- Preparing a square window uses six explicitly reserved integer registers.
All file pointers and all original selector and matrix pointers are preserved. -/
def InputFrom (n base:ℕ) (P:Program) (budget:ℕ) (s:MachineState) (M:File n):Prop:=
  ∃ t f,execute P t {s with pc:=0}=some f ∧ Halted P f ∧ t≤budget ∧
    contents n base f=M ∧ (∀ z,External n base z → f.memory z=s.memory z) ∧
    (∀ i,60600≤ i → i<150144 ∨ 150149< i → f.indices i=s.indices i) ∧ (∀ i,210≤ i → f.registers i=s.registers i)

theorem input_from {n base v:ℕ} {P:Program} {s:MachineState} {M:File n} (run:From n base P v s M):
    InputFrom n base P v s M:=by
  obtain ⟨t,f,ex,hf,ct,value,external,idx,reg⟩:=run
  exact ⟨_,_,ex,hf,ct,value,external,fun i hi _=>idx i hi,reg⟩

theorem input_then {n base v w:ℕ} {P Q:Program} {s:MachineState} {M N:File n} (l:Layout n base s)
    (one:InputFrom n base P v s M)
    (two:∀ g:MachineState,Layout n base g → contents n base g=M →
      (∀ i,60600≤ i → i<150144 ∨ 150149< i → g.indices i=s.indices i) →
      (∀ z,External n base z → g.memory z=s.memory z) → InputFrom n base Q w g N):
    InputFrom n base (sequenceProgram P Q) (v+1+w) s N:=by
  obtain ⟨t,g,ex,hg,ct,value,mem,idx,reg⟩:=one
  have cfg:Layout n base g:=⟨(idx _ (by decide) (by decide)).trans l.dimension,fun i=>(idx _
    (by dsimp [key];omega) (Or.inr (by dsimp [key];omega))).trans (l.pointers i)⟩
  obtain ⟨u,f,ey,hf,cu,last,ext2,id2,re2⟩:=two g cfg value idx mem
  have both:=execute_sequence _ _ {s with pc:=0} g f _ _ ex hg ey
  exact ⟨_,_,both,halted_sequence _ _ _ hf,by omega,last,fun z hz=>(ext2 z hz).trans (mem z hz),
    fun i hi out=>(id2 i hi out).trans (idx i hi out),fun i hi=>(re2 i hi).trans (reg i hi)⟩

end NLARootAssemblyBasisFile
end
