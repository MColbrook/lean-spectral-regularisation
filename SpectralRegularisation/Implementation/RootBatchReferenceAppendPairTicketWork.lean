module

public import SpectralRegularisation.Implementation.RootBatchReferenceOrdinalTableWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation
def appendPairTicket:Program:=[
  .indexLiteral 191500 1 1,.indexAdd 191501 190544 190571 2,.indexAdd 191502 190544 190436 3,
  .read 191501 191501 4,.read 191502 191502 5,.write 31 191501 6,.indexAdd 31 31 191500 7,
  .write 31 191502 8,.indexAdd 31 31 191500 9,.indexAdd 190575 190575 191500 10,.halt]

def ticketResult(a:MachineState):MachineState:=
  let u:=a.indices 190544+a.indices 190571
  let v:=a.indices 190544+a.indices 190436
  let B:=a.indices 31
  {a with
    pc:=10
    indices:=Function.update (Function.update (Function.update (Function.update (Function.update
      a.indices 191500 1) 191501 u) 191502 v) 31 (B+1+1)) 190575 (a.indices 190575+1)
    registers:=Function.update (Function.update a.registers 191501 (a.memory u)) 191502 (a.memory v)
    memory:=Function.update (Function.update a.memory B (a.memory u)) (B+1) (a.memory v)}

theorem append_pair_ticket {n:ℕ} (a:MachineState) (pc:a.pc=0) (words:∀ t,t≤n → a.memory (a.indices 190544+t)=(t:ℝ))
    (bit:a.indices 190571≤n) (rank:a.indices 190436≤n):
    let f:=ticketResult a
    let B:=a.indices 31
    execute appendPairTicket 10 a=some f ∧ Halted appendPairTicket f ∧ f.indices 190575=a.indices 190575+1 ∧
      f.indices 31=B+2 ∧ f.memory B=(a.indices 190571:ℝ) ∧ f.memory (B+1)=(a.indices 190436:ℝ) ∧
      (∀ z,z<B ∨ B+2≤z → f.memory z=a.memory z) ∧
      (∀ q,q∉[31,190575,191500,191501,191502] → f.indices q=a.indices q) ∧
      ∀ q,q≠191501 → q≠191502 → f.registers q=a.registers q:=by
  intro f B
  have go:execute appendPairTicket 10 a=some f:=by simp [appendPairTicket,execute,step,pc,f,ticketResult,Function.update_apply]
  refine ⟨go,rfl,by simp [f,ticketResult],by simp [f,ticketResult,B],?_,?_,?_,?_,?_⟩
  · simp [f,ticketResult,B,Function.update_apply,words _ bit]
  · simp [f,ticketResult,B,words _ rank]
  · intro z out;change z<a.indices 31 ∨ a.indices 31+2≤z at out;simp [f,ticketResult,Function.update_of_ne (show z≠a.indices 31 by omega),
      Function.update_of_ne (show z≠a.indices 31+1 by omega)]
  · intro q ok;simp at ok;simp [f,ticketResult,Function.update_apply,ok]
  · intro q gx gy;simp [f,ticketResult,Function.update_of_ne,gx,gy]
end NLARootBatch.MomentGeometry
end
