module

public import SpectralRegularisation.Implementation.QuotientProductBaseCopyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductBaseRoot
open scoped BigOperators
open DeterministicSpectralRegularisation
open NLAQuotientProductBaseProgram NLAQuotientProductBaseData
open NLAQuotientProductBaseMultiply NLAQuotientProductBaseZero NLAQuotientProductBaseCopy

def baseClock (N : ℕ) : ℕ := NLAToomRootExecution.rootClock 2 N+22*N+60
def baseConstant : ℕ := (∑i ∈ Finset.range 33,NLAToomRootExecution.rootClock 2 i)+764

theorem baseClock_le_constant (N : ℕ) (hN : N ≤ 32) : baseClock N ≤ baseConstant := by
  have hs : NLAToomRootExecution.rootClock 2 N ≤
      ∑i ∈ Finset.range 33,NLAToomRootExecution.rootClock 2 i :=
    Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  unfold baseClock baseConstant
  omega

theorem baseClock_le_linear (N : ℕ) (hN : 0<N) (hSmall : N ≤ 32) : baseClock N ≤ baseConstant*N := by
  apply (baseClock_le_constant N hSmall).trans
  have hm:=Nat.mul_le_mul_left baseConstant (show 1 ≤ N by omega)
  simpa only [Nat.mul_one] using hm

theorem baseProgram_correct (N a b output temp : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (hN : 0<N) (hCount : initial.indices 71000=N)
    (ha : initial.indices 71001=a) (hb : initial.indices 71002=b)
    (ho : initial.indices 71003=output) (htemp : initial.indices 71004=temp)
    (hA : a+2*N ≤ output) (hB : b+2*N ≤ output) (hTemp : output+4*N ≤ temp) :
    ∃ticks final,execute baseProgram ticks initial=some final ∧ Halted baseProgram final ∧
      final.pc=address 7 ∧ Result N a b output temp initial final ∧ ticks ≤ baseClock N := by
  obtain ⟨t0,s0,e0,p0,hc0,hw0,c0⟩:=multiply_phase N a b output temp initial hp hN hCount ha hb ho htemp hA hB hTemp
  obtain ⟨t1,s1,e1,p1,hc1,hw1,c1⟩:=zero_phase N a b output temp initial s0 p0 hN hc0 hw0
  obtain ⟨t2,final,e2,hh,p2,hr,c2⟩:=copy_phase N a b output temp initial s1 p1 hTemp hc1 hw1
  refine ⟨t0+t1+t2,final,?_,hh,p2,hr,?_⟩
  · rw [execute_add,execute_add,e0,Option.bind_some,e1,Option.bind_some,e2]
  · unfold baseClock
    omega

theorem result_frame_in_node (N a b arena : ℕ) (initial final : MachineState)
    (h : Result N a b arena (arena+4*N) initial final) :
    ∀x,x<arena ∨ arena+256*N ≤ x → final.memory x=initial.memory x := by
  intro x hx
  apply h.memoryFrame
  constructor <;> rcases hx with hl|hr
  · left;omega
  · right;omega
  · left;omega
  · right;omega

end NLAQuotientProductBaseRoot
