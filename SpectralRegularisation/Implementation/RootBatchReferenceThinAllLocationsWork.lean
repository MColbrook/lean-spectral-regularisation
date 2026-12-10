module

public import SpectralRegularisation.Implementation.RootBatchReferenceThinFactorFreshnessWork
public import SpectralRegularisation.Implementation.RootBatchReferenceThinPackedFreshnessWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedConditionedPackWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootIndividualReference

structure ThinLocations (lo : ℕ) (f : MachineState) : Prop where
  u : lo≤f.indices 132854
  h : lo≤f.indices 132780
  col : ∀ p,lo≤f.indices (planeColumn p)
  bias : ∀ p,lo≤f.indices (planeBias p)

theorem physical_factor_locations (a z : MachineState) (pc : a.pc=0) (t N b : ℕ) (n1 : 1≤N)
    (budget : (2*N)^4≤2^b) (bits : a.indices 132702=26*b) (mesh : a.registers 132730=groupMesh b)
    (shift : a.registers 132731=(groupMantissa b:ℝ)) (radix : a.registers 132732=((2^(26*b):ℕ):ℝ))
    (src : a.indices 15+2*(a.indices 0*a.indices 1)≤a.indices 31)
    (trace : execute factorAndPack t a=some z) (halt : Halted factorAndPack z) : ThinLocations (a.indices 31) z := by
  obtain ⟨v,g,q,fg,hf,_,_,rows,wid,_,_,usp,_,_,amp,_,room⟩:=ordinary_group_factors a pc src
  obtain ⟨ulo,hlo⟩:=ordinary_factor_freshness a g pc v src fg hf
  let c:={g with pc:=0}
  let U:=fun i k=>NLAPolynomialDegree.readComplex g.memory (g.indices 132854) (i*q+k)
  have occ:=factor_keeps_precision fg
  obtain ⟨u,f,pack,hp,fresh⟩:=pack_matrix_locations c rfl N b (a.indices 0) q U rows wid n1 budget
    (occ.1.trans bits) ((occ.2 _ (by decide)).trans mesh) ((occ.2 _ (by decide)).trans shift)
    ((occ.2 _ (by decide)).trans radix) usp (fun _ _ _ _=>rfl) amp
  obtain ⟨pu,ph,_,_,_,_⟩:=table_source_ports pack
  have both:=execute_sequence _ _ _ _ _ _ _ fg hf pack
  have done:=halted_sequence prepareGroupFactor buildBothPlanes f hp
  have eq:=(execute_halted_trace_unique factorAndPack _ _ _ _ _ trace both halt done).2
  subst z
  refine ⟨?_,?_,fun p=>room.trans (fresh p).1,fun p=>room.trans (fresh p).2⟩
  · change a.indices 31≤f.indices 132854;rw [pu];exact ulo
  · change a.indices 31≤f.indices 132780;rw [ph];exact hlo
end NLARootBatch.Packed
end
