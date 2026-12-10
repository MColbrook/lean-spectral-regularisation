module

public import SpectralRegularisation.Implementation.DiscriminantPhaseLayoutWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLADiscriminantPhaseLayoutSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAExternalUniformMatrixBackend
open NLADiscriminantPhaseLayout

theorem halted_of_fetch (p : Program) (s : MachineState) (h : p[s.pc]?=some .halt) : Halted p s := h

def cacheState (s : MachineState) : MachineState :=
  {s with pc:=3,registers:=Function.update (Function.update (Function.update s.registers
    70 (s.registers 20)) 71 (s.registers 21)) 72 (s.registers 43)}

theorem cache_execute (layout : Layout) (k : ℕ) (s : MachineState) (hp : s.pc=0) :
    execute (layoutProgram layout k) 3 s=some (cacheState s) := by
  have h0 : (layoutProgram layout k)[0]?=some (.copy 70 20 1) := rfl
  have h1 : (layoutProgram layout k)[1]?=some (.copy 71 21 2) := rfl
  have h2 : (layoutProgram layout k)[2]?=some (.copy 72 43 3) := rfl
  simp [execute,step,hp,h0,h1,h2,cacheState]

def gJump (layout : Layout) (s : MachineState) : MachineState :=
  {s with pc:=3+layout.size,indices:=Function.update s.indices 40510 0}

theorem gReturn_execute (layout : Layout) (k : ℕ) (s : MachineState)
    (hf : (layoutProgram layout k)[s.pc]?=some (gStop layout)) :
    execute (layoutProgram layout k) 1 s=some (gJump layout s) := by
  simp [execute,step,hf,gStop,gJump]

def prepared (layout : Layout) (s : MachineState) : MachineState :=
  let u:=run setupAssignments s
  {u with pc:=layout.size+9,registers:=Function.update (Function.update
    (Function.update u.registers 20 (u.registers 70)) 21 (u.registers 71)) 43 (u.registers 72)}

theorem copy_execute (p : Program) (a b next : ℕ) (s : MachineState)
    (hf : p[s.pc]?=some (.copy a b next)) :
    execute p 1 s=some {s with pc:=next,registers:=Function.update s.registers a (s.registers b)} := by
  simp [execute,step,hf]

theorem setup_execute (layout : Layout) (k : ℕ) (s : MachineState)
    (hp : s.pc=3+layout.size) :
    execute (layoutProgram layout k) 6 s=some (prepared layout s) := by
  obtain ⟨he,hs⟩:=program_in_caller (cachePrefix++gBlock layout)
    (restoreTail layout++phaseTail layout k) (setupStop layout) setupAssignments s
    (by simpa only [List.length_append,cachePrefix_length,gBlock_length] using hp)
  rw [←as_setup_embed] at he hs
  change execute (layoutProgram layout k) 3 s=some (run setupAssignments s) at he
  have hTail (i : ℕ) (hi : i<2) :
      (layoutProgram layout k)[layout.size+7+i]?=(restoreTail layout)[i]? := by
    have hLen : (cachePrefix++gBlock layout++setupBlock layout).length=layout.size+7 := by
      simp only [List.length_append,cachePrefix_length,gBlock_length,setupBlock_length]
      omega
    have hsplit : layoutProgram layout k=
        (cachePrefix++gBlock layout++setupBlock layout)++restoreTail layout++phaseTail layout k := by
      simp only [layoutProgram,embedProgram,beforePhase_length,List.append_nil]
      simp [beforePhase,phaseTail,List.append_assoc]
    rw [hsplit,List.append_assoc,List.getElem?_append_right (by rw [hLen];omega),hLen,Nat.add_sub_cancel_left]
    exact List.getElem?_append_left (by simpa [restoreTail] using hi)
  have h1:=hTail 0 (by decide)
  have h2:=hTail 1 (by decide)
  norm_num [restoreTail] at h1 h2
  change execute (layoutProgram layout k) (3+3) s=some (prepared layout s)
  rw [execute_add,he,Option.bind_some]
  rw [setupStop,show 3+layout.size+4=layout.size+7 by omega] at hs
  rw [show 3+layout.size+5=layout.size+8 by omega] at h1
  let u:=run setupAssignments s
  let a : MachineState:={u with pc:=layout.size+7,registers:=Function.update u.registers 20 (u.registers 70)}
  let b : MachineState:={a with pc:=layout.size+8,registers:=Function.update a.registers 21 (a.registers 71)}
  let c : MachineState:={b with pc:=layout.size+9,registers:=Function.update b.registers 43 (b.registers 72)}
  have he0 : execute (layoutProgram layout k) 1 u=some a := copy_execute _ _ _ _ _ hs
  have he1 : execute (layoutProgram layout k) 1 a=some b := copy_execute _ _ _ _ _ h1
  have he2 : execute (layoutProgram layout k) 1 b=some c := copy_execute _ _ _ _ _ h2
  have hc : c=prepared layout s := by simp [c,b,a,u,prepared]
  change execute (layoutProgram layout k) ((1+1)+1) u=some (prepared layout s)
  rw [execute_add,execute_add,he0,Option.bind_some,he1,Option.bind_some,he2,hc]

theorem prepared_layout (layout : Layout) (s : MachineState) (hZero : s.indices 40510=0) :
    (prepared layout s).indices 40300=s.indices 0 ∧
      (prepared layout s).indices 40301=s.indices 16 ∧ (prepared layout s).indices 40302=s.indices 17 := by
  simp [prepared,run,setupAssignments,applyAssignment,destination,value,hZero]

theorem prepared_memory (layout : Layout) (s : MachineState) : (prepared layout s).memory=s.memory := run_memory _ _

theorem prepared_high (layout : Layout) (s : MachineState) (i : ℕ) (hi : 40400 ≤ i) :
    (prepared layout s).indices i=s.indices i := by
  change (run setupAssignments s).indices i=s.indices i
  apply run_index_outside
  simp [setupAssignments,destination];omega

end NLADiscriminantPhaseLayoutSetup
