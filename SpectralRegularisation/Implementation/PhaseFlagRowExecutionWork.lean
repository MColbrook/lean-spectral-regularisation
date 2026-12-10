module

public import SpectralRegularisation.Implementation.PhaseFlagRowProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseFlagRowExecution
open DeterministicSpectralRegularisation NLAPhaseFlagLoad NLAPhaseFlagWrite
open NLAPhaseFlagRowProgram NLAScalarNodeAvoidance

theorem rowProgram_correct (M base source row : ℕ) (D : ℝ)
    (hD : 1≤D) (hSpacing : 2*(M:ℝ)≤D) (a b : ℂ)
    (s : MachineState) (hp : s.pc=0) (hM : s.indices 37000=M)
    (hb : s.indices 37021=base) (hs : s.indices 37020=source) (hj : s.indices 37022=row)
    (hWord : s.registers 31=D)
    (haR : s.memory (source+4*row)=a.re) (haI : s.memory (source+4*row+1)=a.im)
    (hbR : s.memory (source+4*row+2)=b.re) (hbI : s.memory (source+4*row+3)=b.im) :
    ∃ ticks f q,execute rowProgram ticks s=some f ∧ Halted rowProgram f ∧
      f.pc=97 ∧ ticks≤11*Nat.clog 2 (M+1)+80 ∧ f.indices 1=q ∧ q≤M ∧
      f.indices 37001≤1 ∧
      (∀ j : ℕ, j≤M → (j≠q ∨ f.indices 37001=0) → trialThreshold D a≤‖trialValue D j a b‖) ∧
      f.memory=markedMemory s.memory base q (f.indices 37001) ∧
      (∀ z : ℕ, z<base ∨ base+(M+1)≤z → f.memory z=s.memory z) ∧
      (∀ i : ℕ, 5 ≤ i → i≠37001 → i≠37024 → i≠37025 → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 31 ≤ r → f.registers r=s.registers r) := by
  let u : MachineState:={loadState s with pc:=12}
  have hload : execute rowProgram 12 s=some u := load_call s hp
  obtain ⟨w27,w28,w29,w30,wm,wi,wr⟩:=loadState_words s
  rw [hs,hj] at w27 w28 w29 w30
  have uM : u.indices 37000=M := (wi 37000 (by decide) (by decide)).trans hM
  have uD : u.registers 31=D := (wr 31 (by decide) (by decide) (by decide) (by decide)).trans hWord
  have uaR : u.registers 27=a.re := by simpa only [hs,hj] using w27.trans haR
  have uaI : u.registers 28=a.im := by simpa only [hs,hj] using w28.trans haI
  have ubR : u.registers 29=b.re := by simpa only [hs,hj] using w29.trans hbR
  have ubI : u.registers 30=b.im := by simpa only [hs,hj] using w30.trans hbI
  obtain ⟨t,v,q,hnode,hpv,ht,hq,hqM,hflag,hpasses,vm,vi,vr⟩:=
    node_call M D hD hSpacing a b u rfl uM uaR uaI ubR ubI uD
  obtain ⟨k,f,hmark,hh,hpf,hk,fm,fi,fr⟩:=mark_call v hpv
  have vmemory : v.memory=s.memory := vm.trans wm
  have vbase : v.indices 37021=base := (vi 37021 (by omega) (by decide)).trans ((wi 37021 (by decide) (by decide)).trans hb)
  have fflag : f.indices 37001=v.indices 37001 := fi 37001 (by decide) (by decide)
  have fmemory : f.memory=markedMemory s.memory base q (f.indices 37001) := by
    rw [fm,vmemory,vbase,hq,fflag]
  refine ⟨12+t+k,f,q,?_,hh,hpf,by omega,?_,hqM,?_,?_,fmemory,?_,?_,?_⟩
  · rw [execute_add,execute_add,hload,Option.bind_some,hnode,Option.bind_some];exact hmark
  · exact (fi 1 (by decide) (by decide)).trans hq
  · simpa only [fflag] using hflag
  · simpa only [fflag] using hpasses
  · intro z hz
    rw [fmemory]
    unfold markedMemory
    split_ifs
    · rfl
    · apply Function.update_of_ne
      omega
  · intro i hi hflag h24 h25
    exact (fi i h24 h25).trans ((vi i hi hflag).trans (wi i h24 h25))
  · intro r hr
    exact (fr r (by omega)).trans ((vr r (by omega)).trans (wr r (by omega) (by omega) (by omega) (by omega)))

end NLAPhaseFlagRowExecution
