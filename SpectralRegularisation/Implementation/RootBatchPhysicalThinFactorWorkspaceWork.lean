module

public import SpectralRegularisation.Implementation.RootBatchGrowingNamedFactorWorkspaceWork
public import SpectralRegularisation.Implementation.RootBatchRawFactorAndTablesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.FactoredPerturbation NLALocalIterationLowNumeratorInitializationProgram
def thinFactorWords (m w:ℕ):=arenaWords m w+2*(m*w+m+w)
theorem thin_factor_workspace {a f:MachineState}{t:ℕ}(pc:a.pc=0)(N b:ℕ)(n1:1≤N)(budget:(2*N)^4≤2^b)
    (bits:a.indices 132702=26*b)(mesh:a.registers 132730=groupMesh b)(shift:a.registers 132731=(groupMantissa b:ℝ))
    (radix:a.registers 132732=((2^(26*b):ℕ):ℝ))(src:a.indices 15+2*(a.indices 0*a.indices 1)≤a.indices 31)
    (ex:execute factorAndPack t a=some f)(halt:Halted factorAndPack f):
    f.indices 31≤a.indices 31+thinFactorWords (a.indices 0) (a.indices 1):=by
  obtain ⟨v,g,q,fg,hf,_,qle,rows,width,_,_,usp,_,_,amp,_,_⟩:=ordinary_group_factors a pc src
  have allocated:=group_factor_workspace a g pc src fg hf
  let c:={g with pc:=0}
  let U:=fun i j=>NLAPolynomialDegree.readComplex g.memory (g.indices 132854) (i*q+j)
  have old:=factor_keeps_precision fg
  obtain ⟨u,h,go,stop,_,front,_⟩:=pack_complex_matrix c rfl N b (a.indices 0) q U rows width n1 budget
    (old.1.trans bits) ((old.2 _ (by decide)).trans mesh) ((old.2 _ (by decide)).trans shift)
    ((old.2 _ (by decide)).trans radix) usp (fun _ _ _ _=>rfl) amp
  have same:f=relocateState prepareGroupFactor.length h:=(execute_halted_trace_unique _ _ _ _ _ _ ex
    (execute_sequence _ _ _ _ _ _ _ fg hf go) halt (halted_sequence _ _ _ stop)).2
  rw [same]
  change h.indices 31≤_
  change h.indices 31=g.indices 31+2*(a.indices 0*q+a.indices 0+q) at front
  rw [front,allocated]
  have qq:=qle.trans (min_le_right ..)
  have www:=Nat.mul_le_mul_left (a.indices 0) qq
  unfold thinFactorWords
  omega
end NLARootBatch.Packed
end
