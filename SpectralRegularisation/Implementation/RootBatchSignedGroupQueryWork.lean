module

public import SpectralRegularisation.Implementation.RootBatchSignedPackedInputsWork

@[expose] public section

/-! Scale a grouped query from two actual selector words. Their product
is the reciprocal sign denominator, so the program never guesses k.
The result is the dot product against the stored nominal direction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Gather
  NLARootLocalStagePotential NLAResolventTrueVectors

def queryScale : Program := [.literal 131009 1 1,.read 131025 131002 2,.read 131026 131023 3,
  .mul 131017 131025 131026 4,.mul 131017 131024 131017 5,.halt]
def scaleState (s : MachineState) : MachineState :=
  let v:=s.memory (s.indices 131002);let u:=s.memory (s.indices 131023)
  {s with
    pc := 5
    registers := Function.update (Function.update (Function.update (Function.update (Function.update s.registers
      131009 1) 131025 v) 131026 u) 131017 (v*u)) 131017 (s.registers 131024*(v*u))}
def signedQuery := sequenceProgram queryScale query

theorem signed_group_query {N : ℕ} (p : Parameters) (D : SourceData N 1 1) (z : Fin N→ℂ)
    (a f : MachineState) (ticks : ℕ) (h : Signed p D z a f ticks)
    (s : MachineState) (pc : s.pc=0) (side : Bool) (bits rows : ℕ) (H : ℤ)
    (M : ℕ→ℕ→ℤ) (H1 : 1≤H) (radixSize : (4*N:ℤ)*H^2<(2^bits:ℕ))
    (bounds : ∀ i<rows,∀ j<N,-H≤M i j ∧ M i j≤H) (dim : s.indices 131000=N)
    (bound : s.registers 131010=(H:ℝ)) (height : s.indices 131011=rows) (precision : s.indices 131012=bits)
    (zero : s.indices 131022=0) (radix : s.registers 131015=((2^bits:ℕ):ℝ))
    (width : s.registers 131016=((2^bits:ℕ):ℝ)^rows)
    (apart : s.indices 131013+rows≤s.indices 131014)
    (columns : ∀ j<N,column s j=(preparePackedMatrix bits rows N H M).columns j)
    (biasWords : ∀ i<rows,s.memory (s.indices 131013+i)=(preparePackedMatrix bits rows N H M).rowBias i)
    (raw : ∀ j<N,s.memory (s.indices 131002+j)=f.memory (rawSignBase side N a+j))
    (nom : s.memory (s.indices 131023)=f.memory (nominalSignBase side N a)) :
    ∃ t g,execute signedQuery t s=some g ∧ Halted signedQuery g ∧ t≤11*N+rows*(7*bits+27)+13 ∧
      (∀ i<rows,g.memory (s.indices 131014+i)=∑ j∈Finset.range N,(s.registers 131024*(M i j:ℝ))*
        f.memory (nominalSignBase side N a+j)) ∧
      (∀ x,(x<s.indices 131014 ∨ s.indices 131014+rows≤x) → g.memory x=s.memory x) := by
  obtain ⟨k,witness,inputs⟩:=signed_query_inputs p D z a f ticks h
  obtain ⟨σ,marks⟩:=inputs side
  let den:=(scalingDenominator true N k:ℝ)
  let b:={scaleState s with pc:=0}
  have st : execute queryScale 5 s=some (scaleState s) := by simp [execute,step,queryScale,pc,scaleState]
  have halt : Halted queryScale (scaleState s) := rfl
  have signWord (j : ℕ) (hj : j<N) : sign b j=(σ j:ℝ):=by
    simp only [sign,b,scaleState,Function.update_of_ne (by decide : 131009≠131017),Function.update_of_ne (by decide : 131009≠131026),
      Function.update_of_ne (by decide : 131009≠131025),Function.update_self,one_mul,raw j hj,(marks j hj).2.2.1]
  have signs (j : ℕ) (hj : j<N) : -H≤σ j ∧ σ j≤H:=by have low:=(marks j hj).1;have up:=(marks j hj).2.1;omega
  have regs : b.registers 131010=(H:ℝ):=by simpa [b,scaleState] using bound
  obtain ⟨u,last,ex,hq,clk,result,frame⟩:=packed_sign_query b rfl bits rows N H M σ H1 radixSize bounds signs dim regs
    height precision zero (by simpa [b,scaleState] using radix) (by simpa [b,scaleState] using width) apart columns signWord biasWords
  have hi : 0<N:=by have:=D.dimension;omega
  have s0:=marks 0 hi
  have real0 : s.memory (s.indices 131002)=(σ 0:ℝ):=by simpa only [Nat.add_zero] using (raw 0 hi).trans s0.2.2.1
  have nom0 : s.memory (s.indices 131023)=(σ 0:ℝ)/den:=by
    exact nom.trans (by simpa only [Nat.add_zero,den] using s0.2.2.2)
  have σ0 : σ 0=1 ∨ σ 0= -1 := by
    have nonzero : σ 0≠0:=by
      intro hz
      obtain ⟨_,_,_,logic,_,rel,_,_,cert⟩:=h
      have raw0 : f.memory (rawSignBase side N a)=1 ∨ f.memory (rawSignBase side N a)= -1 := by
        cases side
        · simpa only [rawSignBase,Bool.false_eq_true,↓reduceIte,Nat.add_zero,rel.memory] using cert.leftSigns 0 hi
        · simpa only [rawSignBase,↓reduceIte,Nat.add_zero,rel.memory] using cert.rightSigns 0 hi
      have zr : f.memory (rawSignBase side N a)=0:=by simpa only [hz,Nat.add_zero,Int.cast_zero] using s0.2.2.1
      rcases raw0 with h1|h1 <;> linarith
    have lo:=s0.1;have up:=s0.2.1;omega
  have sc : b.registers 131017=s.registers 131024/den:=by
    simp only [b,scaleState,Function.update_self,real0,nom0]
    rcases σ0 with eq|eq <;> rw [eq] <;> push_cast <;> ring
  have all:=execute_sequence queryScale query s (scaleState s) last 5 u st halt ex
  have stop:=halted_sequence queryScale query last hq
  refine ⟨_,_,all,stop,by omega,?_,frame⟩
  intro i hi
  change last.memory (b.indices 131014+i)=_
  rw [result i hi,sc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(marks j (Finset.mem_range.mp hj)).2.2.2]
  dsimp only [den]
  ring

end NLARootBatch.Packed
end
