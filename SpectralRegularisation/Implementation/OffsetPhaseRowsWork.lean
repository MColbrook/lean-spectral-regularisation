module

public import SpectralRegularisation.Implementation.PhaseFlagTrialWork
public import SpectralRegularisation.Implementation.OffsetNodeRowsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAOffsetPhaseRows
open DeterministicSpectralRegularisation NLAOffsetNodeRows NLAScalarTrialSelector

def setup : Program := [
  .indexLiteral 39010 0 1,.indexAdd 0 39000 39010 2,
  .indexAdd 5 39002 39010 3,.indexAdd 6 39003 39010 4,
  .indexAdd 7 39005 39010 5,.mul 24 43 41 6,.mul 25 43 42 7]

def rowsProgram : Program := embedProgram setup nodeRowsProgram [] .halt

def setupState (s : MachineState) : MachineState :=
  let ix:=Function.update s.indices 39010 0
  let ix:=Function.update ix 0 (s.indices 39000)
  let ix:=Function.update ix 5 (s.indices 39002)
  let ix:=Function.update ix 6 (s.indices 39003)
  let ix:=Function.update ix 7 (s.indices 39005)
  let re:=Function.update s.registers 24 (s.registers 43*s.registers 41)
  {s with pc:=7,indices:=ix,registers:=Function.update re 25 (s.registers 43*s.registers 42)}

theorem setup_length : setup.length=7 := by decide

theorem rowsProgram_length : rowsProgram.length=35 := by
  simp [rowsProgram,embedProgram,setup_length,nodeRowsProgram_length]

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute rowsProgram 7 s=some (setupState s) := by
  simp [execute,step,rowsProgram,embedProgram,setup,hp,setupState]

theorem rowsProgram_correct (count pb qb out : ℕ) (a b : ℕ  →  ℂ) (z : ℂ) (r : ℝ)
    (hP : pb+2*count ≤ out) (hQ : qb+2*count ≤ out)
    (s : MachineState) (hp : s.pc=0) (hc : s.indices 39000=count)
    (hpb : s.indices 39002=pb) (hqb : s.indices 39003=qb) (hOut : s.indices 39005=out)
    (hzR : s.registers 41=z.re) (hzI : s.registers 42=z.im) (hr : s.registers 43=r)
    (hA : ∀ i : ℕ, i < count  →  s.memory (pb+2*i)=(a i).re ∧ s.memory (pb+2*i+1)=(a i).im)
    (hB : ∀ i : ℕ, i < count  →  s.memory (qb+2*i)=(b i).re ∧ s.memory (qb+2*i+1)=(b i).im) :
    ∃ ticks f,execute rowsProgram ticks s=some f ∧ Halted rowsProgram f ∧
      f.pc=34 ∧ ticks ≤ 24*count+11 ∧ (∀ i<count,∀ k<4,f.memory (out+4*i+k)=nodeWords (a i) (((r:ℂ)*z)*b i) k) ∧
      (∀ x : ℕ, x<out ∨ out+4*count ≤ x  →  f.memory x=s.memory x) ∧
      (∀ i : ℕ, 8  ≤  i  →  i≠39010  →  f.indices i=s.indices i) ∧
      (∀ v : ℕ, 26  ≤  v  →  f.registers v=s.registers v) := by
  let u:=setupState s
  have hu0 : u.indices 0=count := by simp [u,setupState,hc]
  have huP : u.indices 5=pb := by simp [u,setupState,hpb]
  have huQ : u.indices 6=qb := by simp [u,setupState,hqb]
  have huR : u.registers 24=((r:ℂ)*z).re := by simp [u,setupState,hr,hzR,Complex.mul_re]
  have huI : u.registers 25=((r:ℂ)*z).im := by simp [u,setupState,hr,hzI,Complex.mul_im]
  obtain ⟨t,f,he,hh,hpf,ht,hrows,hm,h0,h3,h5,h6,hi,hre⟩:=
    nodeRowsProgram_in_caller setup [] .halt count pb qb out a b ((r:ℂ)*z) u hP hQ
      (by simp [u,setupState,setup_length]) hu0 huP huQ huR huI (by simp [u,setupState,hOut]) hA hB
  change execute rowsProgram t u=some f at he
  refine ⟨7+t,f,?_,hh,?_,by omega,hrows,hm,?_,?_⟩
  · rw [execute_add,setup_execute s hp,Option.bind_some];exact he
  · simpa only [setup_length] using hpf
  · intro i hn hne
    rw [hi i (by omega)]
    simp [u,setupState,Function.update_of_ne hne,Function.update_of_ne (by omega : i≠0),
      Function.update_of_ne (by omega : i≠5),Function.update_of_ne (by omega : i≠6),Function.update_of_ne (by omega : i≠7)]
  · intro v hv
    rw [hre v (by omega)]
    simp [u,setupState,Function.update_of_ne (by omega : v≠24),Function.update_of_ne (by omega : v≠25)]

def valueWord (memory : ℕ  →  ℝ) (base i : ℕ) : ℂ :=
  ⟨memory (base+2*i),memory (base+2*i+1)⟩

theorem rowsProgram_words_correct (count pb qb out : ℕ) (z : ℂ) (r : ℝ)
    (hP : pb+2*count ≤ out) (hQ : qb+2*count ≤ out)
    (s : MachineState) (hp : s.pc=0) (hc : s.indices 39000=count)
    (hpb : s.indices 39002=pb) (hqb : s.indices 39003=qb) (hOut : s.indices 39005=out)
    (hzR : s.registers 41=z.re) (hzI : s.registers 42=z.im) (hr : s.registers 43=r) :
    ∃ ticks f,execute rowsProgram ticks s=some f ∧ Halted rowsProgram f ∧
      f.pc=34 ∧ ticks ≤ 24*count+11 ∧
      (∀ i<count,∀ k<4,f.memory (out+4*i+k)=nodeWords (valueWord s.memory pb i) (((r:ℂ)*z)*valueWord s.memory qb i) k) ∧
      (∀ x : ℕ, x<out ∨ out+4*count ≤ x  →  f.memory x=s.memory x) ∧
      (∀ i : ℕ, 8  ≤  i  →  i≠39010  →  f.indices i=s.indices i) ∧
      (∀ v : ℕ, 26  ≤  v  →  f.registers v=s.registers v) := by
  exact rowsProgram_correct count pb qb out (valueWord s.memory pb) (valueWord s.memory qb) z r hP hQ
    s hp hc hpb hqb hOut hzR hzI hr (by intro i hi;exact ⟨rfl,rfl⟩) (by intro i hi;exact ⟨rfl,rfl⟩)

end NLAOffsetPhaseRows
