module

public import SpectralRegularisation.Implementation.RootBatchPackedSignQuantArrayStepWork

@[expose] public section

/-! A charged strided input scan writes one complete contiguous array
of signed mesh integers. All source components remain live. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.Packed.QuantArray
open DeterministicSpectralRegularisation

def arrayCode := Scan.code 131074 131070 wordCode

structure State (a s : MachineState) (e : ℝ) (j : ℕ) : Prop where
  pos : s.indices 131074=j
  bound : j≤a.indices 131070
  indices : ∀ i,3 ≤ i → i≠131020 → (i<131074 ∨ 131078 ≤ i) → s.indices i=a.indices i
  registers : ∀ i,5 ≤ i → i≠131026 → (i<131030 ∨ 131033 ≤ i) → s.registers i=a.registers i
  written : ∀ i<j,s.memory (a.indices 131073+i)=(meshInt (atWord a i) e:ℝ)
  frame : ∀ x,(x<a.indices 131073 ∨ a.indices 131073+j≤x) → s.memory x=a.memory x

theorem next_state {a s : MachineState} {j bits H : ℕ} {e : ℝ} (h : State a s e j) (next : j<a.indices 131070)
    (kb : a.indices 131012=bits) (mesh : a.registers 131027=e) (shift : a.registers 131028=(H:ℝ))
    (radix : a.registers 131029=(2:ℝ)^bits) (ep : 0<e) (db : 2*H<2^bits)
    (apart : ∀ i<a.indices 131070,a.indices 131071+i*a.indices 131072<a.indices 131073)
    (inside : ∀ i<a.indices 131070,-(H:ℝ)*e≤atWord a i ∧ atWord a i≤(H:ℝ)*e) :
    ∃ t f,execute wordCode t {s with pc:=0}=some f ∧ Halted wordCode f ∧ t≤7*bits+24 ∧ State a f e (j+1) := by
  let z:={s with pc:=0}
  have ptr:=h.indices 131071 (by decide) (by decide) (by decide)
  have st:=h.indices 131072 (by decide) (by decide) (by decide)
  have out:=h.indices 131073 (by decide) (by decide) (by decide)
  have read : atWord z (z.indices 131074)=atWord a j:=by
    simp only [atWord,z,h.pos,ptr,st]
    exact h.frame _ (Or.inl (apart j next))
  obtain ⟨t,f,ex,hf,counter,pos,write,ix,reg⟩:=one z rfl bits H e
    ((h.indices _ (by decide) (by decide) (by decide)).trans kb)
    ((h.registers _ (by decide) (by decide) (by decide)).trans mesh)
    ((h.registers _ (by decide) (by decide) (by decide)).trans shift)
    ((h.registers _ (by decide) (by decide) (by decide)).trans radix) ep db (read ▸ inside j next)
  change f.memory=Function.update s.memory (s.indices 131073+s.indices 131074) (meshInt (atWord z (z.indices 131074)) e:ℝ) at write
  rw [read,out,h.pos] at write
  refine ⟨t,f,ex,hf,counter,pos.trans (by simp only [z,h.pos]),by omega,?_,?_,?_,?_⟩
  · intro i lo ne away;exact (ix i lo ne away).trans (h.indices i lo ne away)
  · intro i lo ne away;exact (reg i lo ne away).trans (h.registers i lo ne away)
  · intro i hi
    rw [write]
    by_cases last : i=j
    · subst i;simp
    · rw [Function.update_of_ne (show a.indices 131073+i≠a.indices 131073+j by omega)]
      exact h.written i (by omega)
  · intro x hx
    rw [write,Function.update_of_ne (show x≠a.indices 131073+j by omega)]
    exact h.frame x (by omega)

theorem quant_array (a : MachineState) (pc : a.pc=0) (bits H : ℕ) (e : ℝ)
    (first : a.indices 131074=0) (kb : a.indices 131012=bits) (mesh : a.registers 131027=e) (shift : a.registers 131028=(H:ℝ))
    (radix : a.registers 131029=(2:ℝ)^bits) (ep : 0<e) (db : 2*H<2^bits)
    (apart : ∀ i<a.indices 131070,a.indices 131071+i*a.indices 131072<a.indices 131073)
    (inside : ∀ i<a.indices 131070,-(H:ℝ)*e≤atWord a i ∧ atWord a i≤(H:ℝ)*e) :
    ∃ t f,execute arrayCode t a=some f ∧ Halted arrayCode f ∧ t≤a.indices 131070*(7*bits+26)+1 ∧
      (∀ i<a.indices 131070,f.memory (a.indices 131073+i)=(meshInt (atWord a i) e:ℝ)) ∧
      (∀ x,(x<a.indices 131073 ∨ a.indices 131073+a.indices 131070≤x) → f.memory x=a.memory x) ∧
      (∀ i,3 ≤ i → i≠131020 → (i<131074 ∨ 131078 ≤ i) → f.indices i=a.indices i) ∧
      (∀ i,5 ≤ i → i≠131026 → (i<131030 ∨ 131033 ≤ i) → f.registers i=a.registers i) := by
  let N:=a.indices 131070
  let inv:=fun rem s=>∃ j,j+rem=N ∧ State a s e j
  have off (s) (p : inv 0 s) : ¬s.indices 131074<s.indices 131070:=by
    obtain ⟨j,eq,h⟩:=p
    rw [h.pos,h.indices 131070 (by decide) (by decide) (by decide)]
    change j+0=a.indices 131070 at eq;omega
  have step (rem s) (p : inv (rem+1) s) :
      s.indices 131074<s.indices 131070 ∧ ∃ t f,execute wordCode t {s with pc:=0}=some f ∧ Halted wordCode f ∧
      t≤7*bits+24 ∧ inv rem f:=by
    obtain ⟨j,eq,h⟩:=p
    change j+(rem+1)=a.indices 131070 at eq
    obtain ⟨t,f,run,hf,c,d⟩:=next_state h (by omega) kb mesh shift radix ep db apart inside
    exact ⟨by rw [h.pos,h.indices _ (by decide) (by decide) (by decide)];omega,t,f,run,hf,c,j+1,by omega,d⟩
  have initial : inv N a:=⟨0,by omega,first,Nat.zero_le _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,
    fun i hi=>by omega,fun _ _=>rfl⟩
  obtain ⟨t,f,ex,halt,c,rem⟩:=Scan.loop inv off step N a initial
  obtain ⟨j,eq,last⟩:=rem
  have T : j=N:=by omega
  rw [T] at last
  have aa : {a with pc:=0}=a:=by cases a;simp_all
  rw [aa] at ex
  exact ⟨t,_,ex,halt,c,last.written,last.frame,last.indices,last.registers⟩

end NLARootBatch.Packed.QuantArray
end
