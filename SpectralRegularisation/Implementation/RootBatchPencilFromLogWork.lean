module

public import SpectralRegularisation.Implementation.RootBatchPencilRoutePackedFactorsWork
public import SpectralRegularisation.Implementation.RootBatchPencilArenaAllocationWork

@[expose] public section

/-! No packed pencil data are supplied here. From the live record log
and the four high-level node, coordinate and frontier pointers the program
allocates, writes, transposes, and publishes the three required arrays. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Log
  NLAFFTClientReferenceCauchyPencilCharpolyValues

def buildFactors := sequenceProgram (program areaArgs) routedFactors

theorem factors_charge (a : Arena) (small : a.H≤a.N) :
    18+1+(factorsClock a+11)≤4096*(a.N+1)*(a.H+1) := by
  unfold factorsClock NLAOrdinaryRectangularTransposeProgram.transposeClock
  nlinarith only [Nat.mul_le_mul_right a.H small,Nat.zero_le a.N,Nat.zero_le a.H,Nat.zero_le (a.N*a.H)]

theorem build_from_log (s : MachineState) (pc : s.pc=0)
    (live : recordBase (s.indices 130800) (s.indices 131202) (s.indices 130802+1)≤s.indices 31)
    (nodes : s.indices 131141+2*s.indices 130800≤s.indices 31)
    (xa : s.indices 130803+2*s.indices 130800≤s.indices 31) (ya : s.indices 130804+2*s.indices 130800≤s.indices 31) :
    let a:=arenaOf _ _ _ _ live
    let top:=a.R+2*a.N*a.H
    ∃ t f,execute buildFactors t s=some f ∧ Halted buildFactors f ∧ t≤18+1+(factorsClock a+11) ∧
      (∀ i,i<s.indices 31 → f.memory i=s.memory i) ∧
      (∀ i : ℕ, 128000 ≤ i → (i<131200 ∨ 131219 < i) → f.indices i=s.indices i) ∧
      (∀ i : ℕ, 32 ≤ i → f.registers i=s.registers i) ∧
      PencilPorts a.N a.H (s.indices 131141) a.K a.L a.R (s.indices 130803) (s.indices 130804) top f ∧
      let terms:=ledgerTerms (storedTerm a.N a.B f.memory) (recordBase a.N a.B 1) (s.indices 130802) f.memory
      smallMatrix a.H a.K f.memory=Matrix.diagonal (fun i=>(terms i).t) ∧
      leftMatrix a.N a.H a.L f.memory=(fun i j=>(terms i).b j) ∧
      rightMatrix a.N a.H a.R f.memory=(fun i j=>(terms j).a i) := by
  intro a top
  let d:=run areaArgs s
  let e:={d with pc:=0}
  obtain ⟨ex,he,ports,last,mem,reg,keep⟩:=area_layout s pc live
  have raw : s.indices 31≤a.T:=by dsimp [a,arenaOf];omega
  have ix (i : ℕ) (cl : i<131200 ∨ 131219 < i) : e.indices i=s.indices i:=keep i cl
  have pt : a.Ports e:=ports
  have ep : e.indices 131208=a.R+2*a.N*a.H:=last
  obtain ⟨t,f,step,pencil,w,l,r⟩:=prepare_factors a e rfl pt ep
    (by rw [ix 131141 (by decide)];exact nodes.trans raw)
    (by rw [ix 130803 (by decide)];exact xa.trans raw) (by rw [ix 130804 (by decide)];exact ya.trans raw)
  rw [ix 131141 (by decide),ix 130803 (by decide),ix 130804 (by decide)] at pencil
  have all:=execute_sequence _ _ s d f 18 t ex he step.execute
  refine ⟨_,_,all,halted_sequence _ _ _ step.halt,by have:=step.cost;omega,
    fun i hi=>(step.liveMemory i (hi.trans_le raw)).trans (congrFun mem i),
    fun i hi cl=>(step.nat i hi (by omega)).trans (ix i cl),
    fun i hi=>(step.real i hi).trans (congrFun reg i),⟨pencil.dim,pencil.rank,pencil.node,pencil.weight,pencil.left,pencil.right,pencil.xptr,pencil.yptr,pencil.arena,pencil.muLive,pencil.weightLive,pencil.leftLive,pencil.rightLive,pencil.xLive,pencil.yLive⟩,?_⟩
  dsimp only
  rw [bank_terms]
  exact ⟨w,l,r⟩

end NLARootBatch.Log.Pack
end
