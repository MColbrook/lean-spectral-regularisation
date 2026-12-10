module


public import SpectralRegularisation.Implementation.RootAssemblySpectrumLayoutWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblySpectrumWrite
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootAssemblyGridCompact

def configured (s:MachineState):MachineState:=run parentArgs {(saved s) with pc:=0}
def setup:=sequenceProgram saveZ (program parentArgs)
def retain:=sequenceProgram setup compact

theorem setup_run (s:MachineState):
    ∃ g,execute setup 17 {s with pc:=0}=some g ∧ Halted setup g ∧
       g.indices=(configured s).indices ∧ g.registers=(configured s).registers ∧ g.memory=s.memory:=by
  obtain ⟨es,hs⟩:=save_shift s
  have cfg:=program_correct parentArgs {(saved s) with pc:=0} rfl
  have both:=execute_sequence saveZ (program parentArgs) {s with pc:=0} (saved s) _ _ _ es hs cfg.1
  exact ⟨_,both,halted_sequence _ _ _ cfg.2.1,rfl,rfl,run_memory _ _⟩

theorem configured_data (s:MachineState):
    let g:=configured s
    let a:=base (s.indices 150082) (s.indices 114013) (s.indices 150100)
    g.indices 0=s.indices 150082 ∧ g.indices 31=a ∧ g.indices 63=a ∧ (∀ j,111≤j → g.indices j=s.indices j) ∧
    g.memory=s.memory ∧ g.registers 90=s.registers 8 ∧ g.registers 91=s.registers 13 ∧ g.registers 114001=s.registers 114001:=by
  intro g a
  obtain ⟨n,fr,at63,high⟩:=parent_args (saved s)
  have gr:g.registers=(saved s).registers:=run_reals _ _
  refine ⟨n,fr,at63,high,run_memory _ _,?_,?_,?_⟩ <;> rw [gr] <;> simp [saved]

theorem retain_run (s:MachineState)
    (nodes:s.indices 120004+2*s.indices 150082≤base (s.indices 150082) (s.indices 114013) (s.indices 150100))
    (scores:s.indices 114011+2*s.indices 150082≤base (s.indices 150082) (s.indices 114013) (s.indices 150100)):
    let g:=configured s
    let a:=base (s.indices 150082) (s.indices 114013) (s.indices 150100)
    ∃ t f,execute retain t {s with pc:=0}=some f ∧ Halted retain f ∧ t≤15*s.indices 150082+33 ∧
      f.indices 63=a ∧ (∀ j,111≤j → f.indices j=s.indices j) ∧
      f.registers 90=s.registers 8 ∧ f.registers 91=s.registers 13 ∧
      Packed s.memory f.memory a (fun i:Fin (g.indices 0)=>old g i) (kept g (g.indices 0)) :=by
  intro g a
  obtain ⟨q,ex,hq,ix,re,mem⟩:=setup_run s
  have qeq:{q with pc:=0}={g with pc:=0}:=by
    obtain ⟨_,_,_,_,raw,_⟩:=configured_data s
    cases q
    cases eg:g
    simp_all [g]
  obtain ⟨dim,free,ptr,hi,memory,z1,z2,_⟩:=configured_data s
  have nb:g.indices 120004+2*g.indices 0≤g.indices 31:=by rw [hi _ (by decide),dim,free];exact nodes
  have sb:g.indices 114011+2*g.indices 0≤g.indices 31:=by rw [hi _ (by decide),dim,free];exact scores
  obtain ⟨v,f,ef,hf,cv,_,_,fi,rr,packed⟩:=compact_run g nb sb
  have combined:=execute_sequence setup compact {s with pc:=0} q f _ _ ex hq (qeq ▸ ef)
  refine ⟨_,_,combined,halted_sequence _ _ _ hf,?_,?_,?_,(rr _ (by decide)).trans z1,(rr _ (by decide)).trans z2,?_⟩
  · rw [dim] at cv;omega
  · exact (fi 63 (by decide) (by decide) (by decide)).trans ptr
  · intro j hj;exact (fi j (by omega) (by omega) (Or.inr hj)).trans (hi j hj)
  · change Packed s.memory f.memory a _ _
    rwa [memory,free] at packed

end NLARootAssemblySpectrumWrite
end
