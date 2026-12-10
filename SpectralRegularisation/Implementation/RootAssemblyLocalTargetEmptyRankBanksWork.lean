module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetZeroBanksWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def initializeLocalBanks:=sequenceProgram allocateLocalBanks zeroLocalBanks
theorem empty_rank_banks(a:MachineState)(pc:a.pc=0)(right:a.indices 187430=0)(left:a.indices 187440=0):
    let n:=a.indices 180000
    let F:=a.indices 31
    ∃ t f,execute initializeLocalBanks t a=some f ∧ Halted initializeLocalBanks f ∧ t≤32*n+32 ∧
      f.indices 187500=1 ∧ f.indices 187515=n ∧ f.indices 191410=0 ∧
      f.indices 187530=F ∧ f.indices 187531=F+2*n ∧ f.indices 187532=F+4*n ∧ f.indices 187533=F+6*n ∧
      f.indices 31=F+8*n ∧
      (∀ bank,bank∈[187530,187531,187532,187533] → ∀ i,i<n →
        NLAPolynomialDegree.readComplex f.memory (f.indices bank) i=0) ∧
      (∀ y,y<F ∨ F+8*n≤y → f.memory y=a.memory y) ∧
      (∀ j,4≤j → j≠16 → j≠193246 → j∉[31,187500,187515,187530,187531,187532,187533,191410] →
         j<193101 ∨ 193111<j → f.indices j=a.indices j) ∧ ∀ j,1≤j → f.registers j=a.registers j:=by
  intro n F
  obtain ⟨b,ex,hb,w,size,r,b1,b2,b3,b4,front,mem,reg,idx⟩:=allocate_local_banks a pc
  simp only [localWidth,coefficientWords,gramWords,right,left,sup_idem,Nat.zero_mul,Nat.mul_zero,Nat.zero_add,Nat.mul_one,
    Nat.one_mul] at w r b2 b3 b4 front
  change b.indices 187530=F at b1
  have p2:b.indices 187531=F+2*n:=by simpa [n,F] using b2
  have p3:b.indices 187532=F+4*n:=by dsimp [F,n];omega
  have p4:b.indices 187533=F+6*n:=by dsimp [F,n];omega
  have ft:b.indices 31=F+8*n:=by dsimp [F,n];omega
  let c:MachineState:={b with pc:=0}
  obtain ⟨u,f,go,hf,cost,words,frame,fi,fr⟩:=zero_local_banks c rfl (by change b.indices 187530≤b.indices 31;omega)
  change u≤4*(b.indices 31-b.indices 187530)+9 at cost
  rw [ft,b1] at cost
  have out1:f.indices 187530=F:=(fi _ (by decide) (by decide) (by decide)).trans b1
  have out2:f.indices 187531=F+2*n:=(fi _ (by decide) (by decide) (by decide)).trans p2
  have out3:f.indices 187532=F+4*n:=(fi _ (by decide) (by decide) (by decide)).trans p3
  have out4:f.indices 187533=F+6*n:=(fi _ (by decide) (by decide) (by decide)).trans p4
  have zero(y:ℕ)(low:F≤y)(high:y<F+8*n):f.memory y=0:=words y (by change b.indices 187530≤y;omega) (by change y<b.indices 31;omega)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex hb go,halted_sequence _ _ _ hf,by change 22+1+u≤_;omega,
    (fi _ (by decide) (by decide) (by decide)).trans w,(fi _ (by decide) (by decide) (by decide)).trans size,
    (fi _ (by decide) (by decide) (by decide)).trans r,out1,out2,out3,out4,(fi _ (by decide) (by decide) (by decide)).trans ft,?_,?_,
    fun j lo out save unused lim=>(fi j lo out save).trans (idx j unused lim),fun j lo=>(fr j lo).trans (congrFun reg j)⟩
  · intro j v i small
    change NLAPolynomialDegree.readComplex f.memory (f.indices j) i=0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with rfl|rfl|rfl|rfl <;> apply Complex.ext <;>
      change f.memory _=0 <;> apply zero <;>omega
  · intro y outside
    exact (frame y (by change y<b.indices 187530 ∨ b.indices 31≤y;omega)).trans (congrFun mem y)
end NLARootBatch.LocalTarget
end
