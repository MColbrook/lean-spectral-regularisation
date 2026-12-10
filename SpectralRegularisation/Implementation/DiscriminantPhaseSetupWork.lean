module

public import SpectralRegularisation.Implementation.DiscriminantPhaseProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLADiscriminantPhaseSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAExternalUniformMatrixBackend
open NLADiscriminantPhaseProgram

theorem halted_of_fetch (p : Program) (s : MachineState) (h : p[s.pc]?=some .halt) : Halted p s := h

def cacheState (s : MachineState) : MachineState :=
  {s with pc:=3,registers:=Function.update (Function.update (Function.update s.registers
    70 (s.registers 20)) 71 (s.registers 21)) 72 (s.registers 43)}

theorem cache_execute (backend : UniformBackend) (k : ℕ) (s : MachineState) (hp : s.pc=0) :
    execute (discriminantPhaseProgram backend k) 3 s=some (cacheState s) := by
  have h0 : (discriminantPhaseProgram backend k)[0]?=some (.copy 70 20 1) := rfl
  have h1 : (discriminantPhaseProgram backend k)[1]?=some (.copy 71 21 2) := rfl
  have h2 : (discriminantPhaseProgram backend k)[2]?=some (.copy 72 43 3) := rfl
  simp [execute,step,hp,h0,h1,h2,cacheState]

def gJump (backend : UniformBackend) (s : MachineState) : MachineState :=
  {s with pc:=3+gLength backend,indices:=Function.update s.indices 40510 0}

theorem gReturn_execute (backend : UniformBackend) (k : ℕ) (s : MachineState)
    (hf : (discriminantPhaseProgram backend k)[s.pc]?=some (gStop backend)) :
    execute (discriminantPhaseProgram backend k) 1 s=some (gJump backend s) := by
  simp [execute,step,hf,gStop,gJump]

def prepared (backend : UniformBackend) (s : MachineState) : MachineState :=
  let u:=run setupAssignments s
  {u with pc:=gLength backend+9,registers:=Function.update (Function.update
    (Function.update u.registers 20 (u.registers 70)) 21 (u.registers 71)) 43 (u.registers 72)}

theorem copy_execute (p : Program) (a b next : ℕ) (s : MachineState)
    (hf : p[s.pc]?=some (.copy a b next)) :
    execute p 1 s=some {s with pc:=next,registers:=Function.update s.registers a (s.registers b)} := by
  simp [execute,step,hf]

theorem setup_execute (backend : UniformBackend) (k : ℕ) (s : MachineState)
    (hp : s.pc=3+gLength backend) :
    execute (discriminantPhaseProgram backend k) 6 s=some (prepared backend s) := by
  obtain ⟨he,hs⟩:=program_in_caller (cachePrefix++gBlock backend)
    (restoreTail backend++phaseTail backend k) (setupStop backend) setupAssignments s
    (by simpa only [List.length_append,cachePrefix_length,gBlock_length] using hp)
  rw [←as_setup_embed] at he hs
  change execute (discriminantPhaseProgram backend k) 3 s=some (run setupAssignments s) at he
  have hTail (i : ℕ) (hi : i<2) :
      (discriminantPhaseProgram backend k)[gLength backend+7+i]?=(restoreTail backend)[i]? := by
    have hLen : (cachePrefix++gBlock backend++setupBlock backend).length=gLength backend+7 := by
      simp only [List.length_append,cachePrefix_length,gBlock_length,setupBlock_length]
      omega
    have hsplit : discriminantPhaseProgram backend k=
        (cachePrefix++gBlock backend++setupBlock backend)++restoreTail backend++phaseTail backend k := by
      simp only [discriminantPhaseProgram,embedProgram,beforePhase_length,List.append_nil]
      simp [beforePhase,phaseTail,List.append_assoc]
    rw [hsplit,List.append_assoc,List.getElem?_append_right (by rw [hLen];omega),hLen,Nat.add_sub_cancel_left]
    exact List.getElem?_append_left (by simpa [restoreTail] using hi)
  have h1:=hTail 0 (by decide)
  have h2:=hTail 1 (by decide)
  norm_num [restoreTail] at h1 h2
  change execute (discriminantPhaseProgram backend k) (3+3) s=some (prepared backend s)
  rw [execute_add,he,Option.bind_some]
  rw [setupStop,show 3+gLength backend+4=gLength backend+7 by omega] at hs
  rw [show 3+gLength backend+5=gLength backend+8 by omega] at h1
  let u:=run setupAssignments s
  let a : MachineState:={u with pc:=gLength backend+7,registers:=Function.update u.registers 20 (u.registers 70)}
  let b : MachineState:={a with pc:=gLength backend+8,registers:=Function.update a.registers 21 (a.registers 71)}
  let c : MachineState:={b with pc:=gLength backend+9,registers:=Function.update b.registers 43 (b.registers 72)}
  have he0 : execute (discriminantPhaseProgram backend k) 1 u=some a := copy_execute _ _ _ _ _ hs
  have he1 : execute (discriminantPhaseProgram backend k) 1 a=some b := copy_execute _ _ _ _ _ h1
  have he2 : execute (discriminantPhaseProgram backend k) 1 b=some c := copy_execute _ _ _ _ _ h2
  have hc : c=prepared backend s := by simp [c,b,a,u,prepared]
  change execute (discriminantPhaseProgram backend k) ((1+1)+1) u=some (prepared backend s)
  rw [execute_add,execute_add,he0,Option.bind_some,he1,Option.bind_some,he2,hc]

theorem prepared_layout (backend : UniformBackend) (s : MachineState) (hZero : s.indices 40510=0) :
    (prepared backend s).indices 40300=s.indices 0 ∧
      (prepared backend s).indices 40301=s.indices 16 ∧ (prepared backend s).indices 40302=s.indices 17 := by
  simp [prepared,run,setupAssignments,applyAssignment,destination,value,hZero]

theorem prepared_memory (backend : UniformBackend) (s : MachineState) : (prepared backend s).memory=s.memory := run_memory _ _

theorem prepared_high (backend : UniformBackend) (s : MachineState) (i : ℕ) (hi : 40400 ≤ i) :
    (prepared backend s).indices i=s.indices i := by
  change (run setupAssignments s).indices i=s.indices i
  apply run_index_outside
  simp [setupAssignments,destination];omega

end NLADiscriminantPhaseSetup
