module

public import SpectralRegularisation.Implementation.RootAssemblyMomentLowNumeratorFactorPolesWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentLowNumeratorSourceFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentContractSourcePortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAResolventTrueVectors NLARootGeneralCandidate
  NLARootBatch.ReferenceTransport NLARootBatch.Gather NLARootBatch.FactoredPerturbation NLAFFTClientCauchyDenseCanonicalData
  NLARootBatch.PrecisionGroups NLARootBatch.Packed NLALocalIterationLowNumeratorFactorization
open scoped BigOperators Matrix.Norms.L2Operator

def lowNumeratorTargetProgram (side:Bool):=sequenceProgram (factorLowProgram side) (contractLowCofactors side)

structure LowFactorTargets {n r l:ℕ} (D:SourceData n r l) (levels:Fin n→ℕ) (side:Bool) (d:ℕ)
    (z:Fin n→ℂ) (pick:Selected D z) (k:ℕ) (f:MachineState):Prop where
  rank:k≤min (n-d) (numeratorWidth side r l)
  storedRank:f.indices 132853=k
  uLive:f.indices 132854+2*((n-d)*k)≤f.indices 31
  hLive:f.indices 132780+2*k*numeratorWidth side r l≤f.indices 31
  nodesLive:f.indices 181231+2*(n-d)≤f.indices 31
  targetsEnd:f.indices 184205+2*k*n=f.indices 31
  nodes:∀ i:Fin (n-d),NLAPolynomialDegree.readComplex f.memory (f.indices 181231) i.val=
    sourcePole side D (sortedPermutation levels (lowSortedIndex d i))
  factors:
    let U:=rawMatrix f.memory (f.indices 132854) (n-d) k
    let H:=rawMatrix f.memory (f.indices 132780) k (numeratorWidth side r l)
    lowNumerator D levels side d=U*H ∧ Uᴴ*U=diagonal (fun i=>(columnSquare U i:ℂ)) ∧
      (∀ i,(1/4:ℝ)≤columnSquare U i ∧ columnSquare U i≤1) ∧ ‖U‖≤1 ∧
      rawMatrix f.memory (f.indices 184205) k n=H*originalCofactorMatrix side D z pick

theorem low_numerator_and_actual_targets {n r l d F G:ℕ} (D:SourceData n r l) (levels:Fin n→ℕ) (side:Bool)
    (z:Fin n→ℂ) (pick:Selected D z) (s:MachineState) (pc:s.pc=0) (dim:s.indices 180000=n)
    (cut:s.indices 185150=d) (hd:d≤n) (view:SourceView n levels D.X₀ D.W₀ D.eigenvals F s)
    (inputs:NumeratorInputs D G s) (fresh:G≤s.indices 31) (raw:AbsoluteAdjugateSources D z pick s):
    let w:=numeratorWidth side r l
    ∃t f k,execute (lowNumeratorTargetProgram side) t s=some f ∧ Halted (lowNumeratorTargetProgram side) f ∧
      t≤87+(∑ j∈Finset.range (n-d),rowPriceAt D side levels (d+j))+2400*(n+1)*(w+1)^2 ∧
      LowFactorTargets D levels side d z pick k f ∧ s.indices 31≤f.indices 31 ∧
      (∀ x,x<s.indices 31 → f.memory x=s.memory x) ∧ f.indices 186215=s.indices 186215 ∧
      f.indices 186230=s.indices 186230 ∧ f.indices 186231=s.indices 186231:=by
  intro w
  obtain ⟨u,a,k,first,ha,cost,leK,rank,us,hs,grow,old,poles,ns,nodes,fact,gram,squares,op⟩:=
    factor_low_numerator_and_poles D levels side s pc dim cut hd view inputs fresh
  let c:MachineState:={a with pc:=0}
  have originals:=cofactor_sources_after_factor side first grow old raw
  have src:AbsoluteAdjugateSources D z pick c:=
    ⟨originals.rightWidth,originals.leftWidth,originals.rawR,originals.rawL,originals.R,originals.L⟩
  have originalPort:=low_factor_source_ports side first
  have N:c.indices 180000=n:=(originalPort _ (by decide)).trans dim
  obtain ⟨v,g,second,hg,vCost,start,stop,target,frame,_,_⟩:=
    contract_low_cofactors D z pick side c rfl N rank (le_trans leK (min_le_right _ _)) hs src
  have ptr:=contract_source_ports side second
  have af:a.indices 31≤g.indices 31:=by change a.indices 31≤g.indices 184205 at start;omega
  have uPtr:g.indices 132854=a.indices 132854:=ptr _ (by decide)
  have hPtr:g.indices 132780=a.indices 132780:=ptr _ (by decide)
  have nPtr:g.indices 181231=a.indices 181231:=ptr _ (by decide)
  have Ueq:rawMatrix g.memory (g.indices 132854) (n-d) k=rawMatrix a.memory (a.indices 132854) (n-d) k:=by
    rw [uPtr];ext i j;exact matrix_entry_frame us frame i j
  have Heq:rawMatrix g.memory (g.indices 132780) k w=rawMatrix a.memory (a.indices 132780) k w:=by
    rw [hPtr];ext i j;apply matrix_entry_frame _ frame
    change a.indices 132780+2*(k*w)≤a.indices 31;simpa only [Nat.mul_assoc] using hs
  refine ⟨_,_,k,execute_sequence _ _ _ _ _ _ _ first ha second,halted_sequence _ _ _ hg,?_,?_,grow.trans af,?_,?_,?_,?_⟩
  · change u+1+v≤_
    change v≤200*(n+1)*(w+1)^2+60 at vCost
    change u≤26+_+2200*(n-d+1)*(w+1)^2 at cost
    have cmp:=Nat.mul_le_mul_right ((w+1)^2) (Nat.mul_le_mul_left 2200 (show n-d+1≤n+1 by omega))
    nlinarith only [cost,vCost,cmp]
  · refine ⟨leK,(ptr _ (by decide)).trans rank,?_,?_,?_,stop,?_,?_⟩
    · change g.indices 132854+_≤g.indices 31;rw [uPtr];exact us.trans af
    · change g.indices 132780+_≤g.indices 31;rw [hPtr];exact hs.trans af
    · change g.indices 181231+_≤g.indices 31;rw [nPtr];exact ns.trans af
    · intro i;change NLAPolynomialDegree.readComplex g.memory (g.indices 181231) i.val=_
      rw [nPtr];apply Eq.trans _ (nodes i);apply pair_preserved
      all_goals apply frame;change _<a.indices 31;have h:=i.isLt;omega
    · dsimp only
      change lowNumerator D levels side d=_*(_ : Matrix (Fin k) (Fin w) ℂ) ∧ _ 
      change lowNumerator D levels side d=rawMatrix g.memory _ (n-d) k*rawMatrix g.memory _ k w ∧
        (rawMatrix g.memory _ (n-d) k)ᴴ*(rawMatrix g.memory _ (n-d) k)=_ ∧ _ ∧ _ ∧
        rawMatrix g.memory (g.indices 184205) k n=rawMatrix g.memory _ k w*_
      dsimp only [relocateState]
      rw [Ueq,Heq];exact ⟨fact,gram,squares,op,target⟩
  · intro x hx;exact (frame x (hx.trans_le grow)).trans (old x hx)
  all_goals exact (ptr _ (by decide)).trans (originalPort _ (by decide))
end NLARootBatch.MomentConstruction
end
