module

public import SpectralRegularisation.Implementation.RootAssemblyGrowingRectangularProductWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLAFFTClientCauchyDenseCanonicalData
def coreCols (second:Bool):ℕ:=if second then 132853 else 184001
def coreLeft (second:Bool):ℕ:=if second then 184205 else 184022
def coreRight (second:Bool):ℕ:=if second then 184103 else 184004
def routeProduct (second:Bool):List Assignment:=[.literal 184219 0,.add 184200 184020 184219,
  .add 184201 (coreCols second) 184219,.add 184202 184001 184219,.add 184203 (coreLeft second) 184219,
  .add 184204 (coreRight second) 184219]
def coreMultiply (second:Bool):=sequenceProgram (program (routeProduct second)) freshProduct

theorem multiply_coefficients (second:Bool) (s:MachineState) (pc:s.pc=0)
    (lhs:s.indices (coreLeft second)+2*s.indices 184020*s.indices 184001≤s.indices 31)
    (rhs:s.indices (coreRight second)+2*s.indices 184001*s.indices (coreCols second)≤s.indices 31):
    let r:=s.indices 184020
    let k:=s.indices 184001
    let n:=s.indices (coreCols second)
    let F:=s.indices 31
    ∃ t f,execute (coreMultiply second) t s=some f ∧ Halted (coreMultiply second) f ∧
      t=NLAGeneralRectangularProductProgram.clock r n k+19 ∧ f.indices 184205=F ∧ f.indices 31=F+2*r*n ∧
      rawMatrix f.memory F r n=rawMatrix s.memory (s.indices (coreLeft second)) r k * rawMatrix s.memory (s.indices (coreRight second)) k n ∧
      (∀ z,z<F → f.memory z=s.memory z) ∧
      (∀ i:ℕ,120000 ≤ i → i∉[184200,184201,184202,184203,184204,184205,184209,184219] → f.indices i=s.indices i):=by
  intro r k n F
  let a:=run (routeProduct second) s
  let a0:MachineState:={a with pc:=0}
  have ports:a0.indices 184200=r ∧ a0.indices 184201=n ∧ a0.indices 184202=k ∧ a0.indices 184203=s.indices (coreLeft second) ∧
      a0.indices 184204=s.indices (coreRight second) ∧ a0.indices 31=F:=by
    cases second <;> simp [a0,a,routeProduct,r,k,n,F,coreCols,coreLeft,coreRight,run,applyAssignment,value,destination,Function.update]
  obtain ⟨dr,dn,dk,pl,pr,ft⟩:=ports
  have mem:a0.memory=s.memory:=run_memory _ _
  obtain ⟨v,b,ex,hb,time,base,top,out,old,keep⟩:=fresh_product a0 rfl
    (by rw [dr,dk,pl,ft];exact lhs) (by rw [dn,dk,pr,ft];exact rhs)
  rw [dr,dn,dk] at time
  rw [ft] at base
  rw [ft,dr,dn] at top
  rw [dr,dn,dk,pl,pr,ft,mem] at out
  have go:=program_correct (routeProduct second) s pc
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go.1 go.2.1 ex,halted_sequence _ _ _ hb,?_,base,top,out,?_,?_⟩
  · change 6+1+v=_;omega
  · intro z hz;exact (old z (ft ▸ hz)).trans (congrFun mem z)
  · intro i hi ni
    have not5:i≠184205:=by simp at ni;tauto
    have not9:i≠184209:=by simp at ni;tauto
    apply (keep _ hi not5 not9).trans
    change (run (routeProduct second) s).indices i=s.indices i
    apply run_index_outside;intro x hx h
    have no:i∉(routeProduct second).map destination:=by simpa [routeProduct,destination] using (show i≠184219 ∧ i≠184200 ∧ i≠184201 ∧ i≠184202 ∧ i≠184203 ∧ i≠184204 by simp at ni;tauto)
    exact no (List.mem_map.mpr ⟨x,hx,h.symm⟩)
end NLARootBatch.FactoredPerturbation
end
