module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorBlockWork
public import SpectralRegularisation.Implementation.RootBatchRecurrentNumeratorGatherPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.ExactHead
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAResolventTrueVectors
  NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootIndividualReference NLARootBatch.ReferencePrecision
  NLARootLocalStagePotential NLAIndividualReferenceSelector NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData
def sortedSource {n r l:ℕ} (D:SourceData n r l) (levels:Fin n→ℕ) (left:Bool):Matrix (Fin n) (Fin (numeratorWidth left r l)) ℂ:=
  fun i k=>scaledNumeratorEntry left D (sortedPermutation levels i) k.val
def sortedPoles {n r l:ℕ} (D:SourceData n r l) (levels:Fin n→ℕ) (left:Bool):Fin n→ℂ:=
  fun i=>sourcePole left D (sortedPermutation levels i)
def fullRange:List Assignment:=[.literal 3 0,.add 178100 180000 3,.literal 133024 0,.add 133022 180000 3,.add 133021 180000 3]
def gatherFullSource (left:Bool):=sequenceProgram (program fullRange) (gatherNumeratorBlock left)
/-- The same sorted-source traversal as fetch_low_numerator, started at rank zero on both orientations. -/
theorem full_sorted_source {p:Parameters} {r l j F G:ℕ} {seed current:CMatrix p.n} {ref ready chose:MachineState}
    (obs:RoundObservation p seed current j ref ready chose) (flag:chose.indices 114016=2) (D:SourceData p.n r l)
    (W:D.W₀=physicalW p.n ref) (left:Bool) (a:MachineState) (pc:a.pc=0) (dim:a.indices 180000=p.n):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let w:=numeratorWidth left r l
    SourceView p.n levels D.X₀ D.W₀ D.eigenvals F a → NumeratorInputs D G a → G≤a.indices 31 →
    ∃ t f,execute (gatherFullSource left) t a=some f ∧ Halted (gatherFullSource left) f ∧ t≤20+23*p.n*w+106*p.n+4519*p.n*p.L ∧
      f.indices 181230=a.indices 31 ∧ f.indices 181231=a.indices 31+2*(p.n*w) ∧ f.indices 31=f.indices 181231+2*p.n ∧
      rawMatrix f.memory (f.indices 181230) p.n w=sortedSource D levels left ∧
      vectorWords p.n f.memory (f.indices 181231)=sortedPoles D levels left ∧ ∀ x,x<a.indices 31 → f.memory x=a.memory x:=by
  intro levels w view inputs fresh
  let c:MachineState:={run fullRange a with pc:=0}
  have ctl:c.indices 178100=p.n ∧ c.indices 133024=0 ∧ c.indices 133022=p.n ∧ c.indices 133021=0+p.n:=by
    simp [c,fullRange,run,applyAssignment,destination,value,dim]
  have idx(i:ℕ)(h:i∉fullRange.map destination):c.indices i=a.indices i:=by
    change (run fullRange a).indices i=a.indices i
    apply run_index_outside;intro z hz eq;exact h (List.mem_map.mpr ⟨z,hz,eq.symm⟩)
  have mem:c.memory=a.memory:=run_memory fullRange a
  have top:c.indices 31=a.indices 31:=idx _ (by decide)
  have v:SourceView p.n levels D.X₀ D.W₀ D.eigenvals F c:=view.transport (top ▸ view.live) (fun i _=>congrFun mem i)
    (fun i h=>idx i (by simp [fullRange,destination] at h ⊢;omega))
  have u:NumeratorInputs D G c:=inputs.transport (fun i _=>congrFun mem i)
    (fun i h=>idx i (by simp [fullRange,destination] at h ⊢;omega))
  obtain ⟨k,f,go,hf,rows,old,base,pole,ft,_,_,cost⟩:=gather_numerator_block left c rfl ctl.1 ctl.2.1 ctl.2.2.1 ctl.2.2.2 v u (top ▸ fresh) (by omega)
  obtain ⟨init,hi,_⟩:=program_correct fullRange a pc
  rw [top] at rows base pole ft old
  have sum:(∑ j∈Finset.range p.n,rowPriceAt D left levels (0+j))=∑ i:Fin p.n,rowPrice D left levels i:=by
    rw [Finset.sum_range];simp [rowPriceAt]
  rw [sum] at cost
  have bound:=recurrent_numerator_gather_price obs flag D W left
  change (∑ i:Fin p.n,rowPrice D left levels i)≤23*p.n*w+106*p.n+4519*p.n*p.L at bound
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ init hi go,halted_sequence _ _ _ hf,?_,base,pole,?_,?_,?_,?_⟩
  · change 5+1+k≤_;omega
  · change f.indices 31=f.indices 181231+2*p.n;rw [pole];exact ft
  · change rawMatrix f.memory (f.indices 181230) p.n w=_;rw [base];ext i j
    exact rows.words i.val i.isLt i (by omega) j.val j.isLt
  · change vectorWords p.n f.memory (f.indices 181231)=_;rw [pole];funext i;exact rows.nodes i.val i.isLt i (by omega)
  · intro x hx;exact (old x hx).trans (congrFun mem x)
end NLARootBatch.ExactHead
end
