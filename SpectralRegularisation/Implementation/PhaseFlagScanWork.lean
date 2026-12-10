module

public import SpectralRegularisation.Implementation.PhaseExclusionFlagsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseFlagScan
open DeterministicSpectralRegularisation

/-- Scan ordinary real flags. The stopping index is never an input. -/
def scanProgram : Program := [
  .indexLiteral 1 0 1,.indexLiteral 2 1 2,.indexAdd 3 37021 1 3,.literal 1 0 4,
  .read 0 3 5,.branchLT 1 0 6 8,.indexAdd 1 1 2 7,.indexAdd 3 3 2 4,.halt]

def readState (s : MachineState) : MachineState :=
  {s with pc:=8,registers:=Function.update s.registers 0 (s.memory (s.indices 3))}

def bumpState (s : MachineState) : MachineState :=
  {s with pc:=4,indices:=Function.update (Function.update s.indices 1 (s.indices 1+1)) 3 (s.indices 3+1),registers:=Function.update s.registers 0 (s.memory (s.indices 3))}

def ready (s : MachineState) : MachineState :=
  {s with pc:=4,indices:=Function.update (Function.update (Function.update s.indices 1 0) 2 1) 3 (s.indices 37021),registers:=Function.update s.registers 1 0}

theorem scanProgram_length : scanProgram.length=9 := by decide

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute scanProgram 4 s=some (ready s) := by
  simp [execute,step,scanProgram,ready,hp]

theorem finish_execute (s : MachineState) (hp : s.pc=4) (hz : s.registers 1=0)
    (hm : s.memory (s.indices 3)≤0) : execute scanProgram 2 s=some (readState s) := by
  have hn : ¬0<s.memory (s.indices 3) := by linarith
  simp [execute,step,scanProgram,readState,hp,hz,hn]

theorem bump_execute (s : MachineState) (hp : s.pc=4) (hz : s.registers 1=0)
    (ho : s.indices 2=1) (hm : 0<s.memory (s.indices 3)) :
    execute scanProgram 4 s=some (bumpState s) := by
  simp [execute,step,scanProgram,bumpState,hp,hz,ho,hm]

theorem scan_loop (count : ℕ) : ∀ (base start : ℕ) (s : MachineState),
    s.pc=4 → s.indices 1=start → s.indices 3=base+start →
    s.indices 2=1 → s.registers 1=0 →
    (∀ k : ℕ, k<count → 0<s.memory (base+start+k)) →
    s.memory (base+start+count)≤0 →
    ∃ ticks f, execute scanProgram ticks s=some f ∧ f.pc=8 ∧ ticks≤4*count+2 ∧
      f.indices 1=start+count ∧ f.indices 3=base+start+count ∧
      f.registers 0=s.memory (base+start+count) ∧ f.memory=s.memory ∧
      (∀ i : ℕ, 4 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 2 ≤ r → f.registers r=s.registers r) := by
  induction count with
  | zero =>
    intro base start s hp hs hptr ho hz hbefore hlast
    have hm : s.memory (s.indices 3)≤0 := by simpa [hptr] using hlast
    refine ⟨2,readState s,finish_execute s hp hz hm,rfl,by omega,?_,?_,?_,rfl,?_,?_⟩
    · simpa [readState] using hs
    · simpa [readState] using hptr
    · simp [readState,hptr]
    · intro i hi; rfl
    · intro r hr
      simp [readState,Function.update_of_ne (by omega : r≠0)]
  | succ count ih =>
    intro base start s hp hs hptr ho hz hbefore hlast
    have hm : 0<s.memory (s.indices 3) := by simpa [hptr] using hbefore 0 (by omega)
    let u:=bumpState s
    have hu : execute scanProgram 4 s=some u := bump_execute s hp hz ho hm
    have us : u.indices 1=start+1 := by simp [u,bumpState,hs]
    have up : u.indices 3=base+(start+1) := by simp [u,bumpState,hptr,Nat.add_assoc]
    have uo : u.indices 2=1 := by simpa [u,bumpState] using ho
    have uz : u.registers 1=0 := by simpa [u,bumpState] using hz
    have ub : ∀ k : ℕ, k<count → 0<u.memory (base+(start+1)+k) := by
      intro k hk
      simpa [u,bumpState,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hbefore (k+1) (by omega)
    have ul : u.memory (base+(start+1)+count)≤0 := by
      simpa [u,bumpState,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hlast
    obtain ⟨t,f,he,hpf,ht,hf1,hf3,hfr,hmem,hidx,hreal⟩:=ih base (start+1) u rfl us up uo uz ub ul
    refine ⟨4+t,f,?_,hpf,by omega,?_,?_,?_,hmem,?_,?_⟩
    · rw [execute_add,hu,Option.bind_some];exact he
    · simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hf1
    · simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hf3
    · simpa [u,bumpState,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hfr
    · intro i hi
      rw [hidx i hi]
      simp [u,bumpState,Function.update_of_ne (by omega : i≠1),Function.update_of_ne (by omega : i≠3)]
    · intro r hr
      rw [hreal r hr]
      simp [u,bumpState,Function.update_of_ne (by omega : r≠0)]

theorem scanProgram_correct (M base : ℕ) (s : MachineState) (hp : s.pc=0)
    (hb : s.indices 37021=base)
    (hbits : ∀ j : ℕ, j≤M → s.memory (base+j)=0 ∨ s.memory (base+j)=1)
    (hhole : ∃ j : ℕ, j≤M ∧ s.memory (base+j)=0) :
    ∃ ticks f q, execute scanProgram ticks s=some f ∧ Halted scanProgram f ∧
      f.pc=8 ∧ ticks≤4*M+6 ∧ f.indices 1=q ∧ q≤M ∧
      f.registers 0=0 ∧ s.memory (base+q)=0 ∧
      (∀ j : ℕ, j<q → 0<s.memory (base+j)) ∧ f.memory=s.memory ∧
      (∀ i : ℕ, 4 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 2 ≤ r → f.registers r=s.registers r) := by
  let q:=Nat.find hhole
  have hq : q≤M ∧ s.memory (base+q)=0 := Nat.find_spec hhole
  have hbefore : ∀ j : ℕ, j<q → 0<s.memory (base+j) := by
    intro j hj
    rcases hbits j (by omega) with hz|ho
    · have hn:=Nat.find_min' hhole (show j≤M ∧ s.memory (base+j)=0 from ⟨by omega,hz⟩)
      change q≤j at hn
      omega
    · linarith
  have rb : (ready s).indices 3=base+0 := by simp [ready,hb]
  have rbefore : ∀ k : ℕ, k<q → 0<(ready s).memory (base+0+k) := by simpa [ready] using hbefore
  have rlast : (ready s).memory (base+0+q)≤0 := by simp [ready,hq.2]
  obtain ⟨t,f,he,hpf,ht,hf1,hf3,hfr,hmem,hidx,hreal⟩:=scan_loop q base 0 (ready s) rfl (by simp [ready]) rb (by simp [ready]) (by simp [ready]) rbefore rlast
  refine ⟨4+t,f,q,?_,?_,hpf,by omega,?_,hq.1,?_,hq.2,hbefore,hmem,?_,?_⟩
  · rw [execute_add,setup_execute s hp,Option.bind_some];exact he
  · simp [Halted,scanProgram,hpf]
  · simpa using hf1
  · simpa [ready,hq.2] using hfr
  · intro i hi
    rw [hidx i hi]
    simp [ready,Function.update_of_ne (by omega : i≠1),Function.update_of_ne (by omega : i≠2),Function.update_of_ne (by omega : i≠3)]
  · intro r hr
    rw [hreal r hr]
    simp [ready,Function.update_of_ne (by omega : r≠1)]

end NLAPhaseFlagScan
