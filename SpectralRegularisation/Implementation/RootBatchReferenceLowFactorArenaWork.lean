module

public import SpectralRegularisation.Implementation.RootBatchGrowingNamedFactorWorkspaceWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentLowNumeratorFactorWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentLowNumeratorPolesWork
public import SpectralRegularisation.Implementation.RootAssemblyPhysicalGrowingThinFactorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 13000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAResolventTrueVectors
  NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.FactoredPerturbation
  NLAFFTClientCauchyDenseCanonicalData NLARootBatch.Packed NLALocalIterationLowNumeratorFactorization
open scoped BigOperators Matrix.Norms.L2Operator

theorem factor_low_with_arena {n r l d F G:ℕ} (D:SourceData n r l) (levels:Fin n→ℕ) (left:Bool)
    (s:MachineState) (pc:s.pc=0) (dim:s.indices 180000=n) (cut:s.indices 185150=d) (hd:d≤n)
    (view:SourceView n levels D.X₀ D.W₀ D.eigenvals F s) (inputs:NumeratorInputs D G s) (fresh:G≤s.indices 31):
    let w:=numeratorWidth left r l
    let k:=n-d
    ∃ t f rank,execute (factorLowProgram left) t s=some f ∧ Halted (factorLowProgram left) f ∧
      t≤26+(∑ j∈Finset.range k,rowPriceAt D left levels (d+j))+2200*(k+1)*(w+1)^2 ∧ rank≤min k w ∧
      f.indices 132853=rank ∧ f.indices 132854+2*(k*rank)≤f.indices 31 ∧ f.indices 132780+2*rank*w≤f.indices 31 ∧
      s.indices 31≤f.indices 31 ∧ (∀ x,x<s.indices 31 →f.memory x=s.memory x) ∧
      (f.indices 181231=s.indices 31+2*(k*w)) ∧ f.indices 181231+2*k≤f.indices 31 ∧
      (∀ i:Fin k,NLAPolynomialDegree.readComplex f.memory (f.indices 181231) i.val=sourcePole left D (sortedPermutation levels (lowSortedIndex d i))) ∧
      f.indices 31=s.indices 31+2*(k*w)+2*k+NLALocalIterationLowNumeratorInitializationProgram.arenaWords k w ∧
      let U:=rawMatrix f.memory (f.indices 132854) k rank
      let H:=rawMatrix f.memory (f.indices 132780) rank w
      lowNumerator D levels left d=U*H ∧ Uᴴ*U=diagonal (fun i=>(columnSquare U i:ℂ)) ∧
        (∀ i,(1/4:ℝ)≤columnSquare U i ∧ columnSquare U i≤1) ∧ ‖U‖≤1:=by
  intro w k
  obtain ⟨u,a,fetch,ha,price,source,rows,mat,node,top,before,_,num⟩:=fetch_low_numerator_poles D levels left s pc dim cut hd view inputs fresh
  have freshDim:a.indices 180000=n:=(execute_keeps_index _ _ _ _ _ (by cases left <;>unfold programKeepsIndex <;>decide +kernel) fetch).trans dim
  have freshCut:a.indices 185150=d:=(execute_keeps_index _ _ _ _ _ (by cases left <;>unfold programKeepsIndex <;>decide +kernel) fetch).trans cut
  let c:MachineState:={run (factorLowArgs left) {a with pc:=0} with pc:=0}
  have wd:a.indices (rowWidthPort left)=w:=by cases left <;> first | exact num.left_rank | exact num.right_rank
  have cfg:c.indices 0=k ∧ c.indices 1=w ∧ c.indices 15=s.indices 31:=by
    cases left <;> simp [c,run,factorLowArgs,rowWidthPort,applyAssignment,destination,value,freshDim,freshCut,k,mat] at wd ⊢ <;> exact wd
  obtain ⟨K,W,ptr⟩:=cfg
  have ct:c.indices 31=a.indices 31:=by simp [c,run,factorLowArgs,applyAssignment,destination,value]
  have cm:c.memory=a.memory:=run_memory (factorLowArgs left) _
  change a.indices 31=s.indices 31+2*(k*w)+2*k at top
  obtain ⟨t,g,rk,step,hg,clk,lim,_,rank,_,us,hs,grow,old,eq⟩:=factor_ordinary_source c rfl (by rw [K,W,ptr,ct,top];omega)
  have finalArena:=group_factor_workspace c g rfl (by rw [K,W,ptr,ct,top];omega) step hg
  rw [K,W,ct,top] at finalArena
  dsimp only at eq
  simp only [K,W] at clk lim us hs
  rw [K,W] at eq
  rw [cm,ptr] at eq
  obtain ⟨fact,gram,squares,op⟩:=eq
  obtain ⟨setup,hh,_⟩:=program_correct (factorLowArgs left) {a with pc:=0} rfl
  have srcNode:c.indices 181231=a.indices 181231:=by cases left <;> simp [c,run,factorLowArgs,applyAssignment,destination,value]
  have keepNode:g.indices 181231=a.indices 181231:=(execute_keeps_index _ _ _ _ _ (by unfold programKeepsIndex;decide +kernel) step).trans srcNode
  change a.indices 181231=s.indices 31+2*(k*w) at node
  refine ⟨_,_,rk,execute_sequence _ _ _ _ _ _ _ fetch ha (execute_sequence _ _ _ _ _ _ _ setup hh step),
    halted_sequence _ _ _ (halted_sequence _ _ _ hg),?_,lim,rank,us,hs,?_,?_,keepNode.trans node,?_,?_,finalArena,source.symm.trans fact,gram,squares,op⟩
  · change u≤20+∑ j∈Finset.range k,rowPriceAt D left levels (d+j) at price
    change u+1+(4+1+t)≤_;omega
  · change s.indices 31≤g.indices 31
    change c.indices 31≤g.indices 31 at grow;rw [ct,top] at grow;omega
  · intro x hx
    have live:x<c.indices 31:=by rw [ct,top];omega
    exact (old x live).trans ((congrFun cm x).trans (before x hx))
  · change g.indices 181231+2*k≤g.indices 31
    change c.indices 31≤g.indices 31 at grow
    rw [keepNode,node];rw [ct,top] at grow;exact grow
  · intro i
    change NLAPolynomialDegree.readComplex g.memory (g.indices 181231) i.val=_
    rw [keepNode,node]
    apply Eq.trans _ (rows.nodes i.val i.isLt (lowSortedIndex d i) rfl)
    apply pair_preserved
    all_goals
      apply Eq.trans (old _ _) (congrFun cm _)
      rw [ct,top];have h:=i.isLt;omega
end NLARootBatch.MomentConstruction
end
