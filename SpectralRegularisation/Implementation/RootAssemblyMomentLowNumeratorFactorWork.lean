module

public import SpectralRegularisation.Implementation.RootAssemblyMomentLowNumeratorLoadWork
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

def factorLowArgs (left:Bool):List Assignment:=[.literal 187409 0,.sub 0 180000 185150,
   .add 1 (rowWidthPort left) 187409,.add 15 181230 187409]
def factorLowProgram (left:Bool):=sequenceProgram (fetchLowNumerator left)
  (sequenceProgram (program (factorLowArgs left)) prepareGroupFactor)

theorem factor_low_numerator {n r l d F G:ℕ} (D:SourceData n r l) (levels:Fin n→ℕ) (left:Bool)
    (s:MachineState) (pc:s.pc=0) (dim:s.indices 180000=n) (cut:s.indices 185150=d) (hd:d≤n)
    (view:SourceView n levels D.X₀ D.W₀ D.eigenvals F s) (inputs:NumeratorInputs D G s) (fresh:G≤s.indices 31):
    let w:=numeratorWidth left r l
    let k:=n-d
    ∃ t f rank,execute (factorLowProgram left) t s=some f ∧ Halted (factorLowProgram left) f ∧
      t≤26+(∑ j∈Finset.range k,rowPriceAt D left levels (d+j))+2200*(k+1)*(w+1)^2 ∧ rank≤min k w ∧
      f.indices 132853=rank ∧ f.indices 132854+2*(k*rank)≤f.indices 31 ∧ f.indices 132780+2*rank*w≤f.indices 31 ∧
      s.indices 31≤f.indices 31 ∧ (∀ x,x<s.indices 31 →f.memory x=s.memory x) ∧
      let U:=rawMatrix f.memory (f.indices 132854) k rank
      let H:=rawMatrix f.memory (f.indices 132780) rank w
      lowNumerator D levels left d=U*H ∧ Uᴴ*U=diagonal (fun i=>(columnSquare U i:ℂ)) ∧
        (∀ i,(1/4:ℝ)≤columnSquare U i ∧ columnSquare U i≤1) ∧ ‖U‖≤1:=by
  intro w k
  obtain ⟨u,a,fetch,ha,price,source,_,mat,top,before,_,num⟩:=fetch_low_numerator D levels left s pc dim cut hd view inputs fresh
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
  dsimp only at eq
  simp only [K,W] at clk lim us hs
  rw [K,W] at eq
  rw [cm,ptr] at eq
  obtain ⟨fact,gram,squares,op⟩:=eq
  obtain ⟨setup,hh,_⟩:=program_correct (factorLowArgs left) {a with pc:=0} rfl
  refine ⟨_,_,rk,execute_sequence _ _ _ _ _ _ _ fetch ha (execute_sequence _ _ _ _ _ _ _ setup hh step),
    halted_sequence _ _ _ (halted_sequence _ _ _ hg),?_,lim,rank,us,hs,?_,?_,source.symm.trans fact,gram,squares,op⟩
  · change u≤20+∑ j∈Finset.range k,rowPriceAt D left levels (d+j) at price
    change u+1+(4+1+t)≤_;omega
  · change s.indices 31≤g.indices 31
    change c.indices 31≤g.indices 31 at grow;rw [ct,top] at grow;omega
  · intro x hx
    have live:x<c.indices 31:=by rw [ct,top];omega
    exact (old x live).trans ((congrFun cm x).trans (before x hx))
end NLARootBatch.MomentConstruction
end
