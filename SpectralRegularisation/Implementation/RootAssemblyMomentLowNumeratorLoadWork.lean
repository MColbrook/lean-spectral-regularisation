module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorBlockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAResolventTrueVectors
  NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups
open scoped BigOperators

def lowSortedIndex {n:ℕ} (d:ℕ) (i:Fin (n-d)):Fin n:=⟨d+i.val,by have:=i.isLt;omega⟩
def lowNumerator {n r l:ℕ} (D:SourceData n r l) (levels:Fin n→ℕ) (left:Bool) (d:ℕ):
    Matrix (Fin (n-d)) (Fin (numeratorWidth left r l)) ℂ:=
  fun i j=>scaledNumeratorEntry left D (sortedPermutation levels (lowSortedIndex d i)) j.val
def prepareLowRange:List Assignment:=[.literal 187409 0,.add 178100 180000 187409,.add 133024 185150 187409,
  .sub 133022 180000 185150,.add 133021 180000 187409]
def fetchLowNumerator (left:Bool):=sequenceProgram (program prepareLowRange) (gatherNumeratorBlock left)

theorem fetch_low_numerator {n r l d F G:ℕ} (D:SourceData n r l) (levels:Fin n→ℕ) (left:Bool)
    (s:MachineState) (pc:s.pc=0) (dim:s.indices 180000=n) (cut:s.indices 185150=d) (hd:d≤n)
    (view:SourceView n levels D.X₀ D.W₀ D.eigenvals F s) (inputs:NumeratorInputs D G s) (fresh:G≤s.indices 31):
    let width:=numeratorWidth left r l
    let matrix:=s.indices 31
    ∃ t f,execute (fetchLowNumerator left) t s=some f ∧ Halted (fetchLowNumerator left) f ∧
      t≤20+∑ j∈Finset.range (n-d),rowPriceAt D left levels (d+j) ∧
      (NLAFFTClientCauchyDenseCanonicalData.rawMatrix f.memory matrix (n-d) width)=lowNumerator D levels left d ∧
      NumeratorRows left D levels d (n-d) matrix (matrix+2*((n-d)*width)) f.memory ∧ f.indices 181230=matrix ∧
      f.indices 31=matrix+2*((n-d)*width)+2*(n-d) ∧ (∀ x,x<matrix → f.memory x=s.memory x) ∧
      SourceView n levels D.X₀ D.W₀ D.eigenvals F f ∧ NumeratorInputs D G f:=by
  intro width matrix
  let c:MachineState:={run prepareLowRange s with pc:=0}
  have ports:c.indices 178100=n ∧ c.indices 133024=d ∧ c.indices 133022=n-d ∧ c.indices 133021=n:=by
    simp [c,prepareLowRange,run,applyAssignment,destination,value,dim,cut]
  have idx(i:ℕ)(h:i∉prepareLowRange.map destination):c.indices i=s.indices i:=by
    change (run prepareLowRange s).indices i=s.indices i
    apply run_index_outside;intro z hz eq;exact h (List.mem_map.mpr ⟨z,hz,eq.symm⟩)
  have mem:c.memory=s.memory:=run_memory prepareLowRange s
  have top:c.indices 31=s.indices 31:=idx _ (by decide)
  have v:SourceView n levels D.X₀ D.W₀ D.eigenvals F c:=view.transport (top ▸ view.live) (fun i _=>congrFun mem i)
    (fun i h=>idx i (by simp [prepareLowRange,destination] at h ⊢;omega))
  have num:NumeratorInputs D G c:=inputs.transport (fun i _=>congrFun mem i)
    (fun i h=>idx i (by simp [prepareLowRange,destination] at h ⊢;omega))
  obtain ⟨u,f,run,hf,rows,old,base,_,ft,last,numlast,cost⟩:=
    gather_numerator_block left c rfl ports.1 ports.2.1 ports.2.2.1
      (ports.2.2.2.trans (by omega)) v num (top ▸ fresh) (by omega)
  obtain ⟨go,hh,_⟩:=program_correct prepareLowRange s pc
  rw [top] at rows old base ft
  let out:=relocateState (program prepareLowRange).length f
  refine ⟨_,out,execute_sequence _ _ _ _ _ _ _ go hh run,halted_sequence _ _ _ hf,?_,?_,rows,base,ft,?_,
    last.transport last.live (fun _ _=>rfl) (fun _ _=>rfl),numlast.transport (fun _ _=>rfl) (fun _ _=>rfl)⟩
  · change 5+1+u≤_;omega
  · ext i j;exact rows.words i.val i.isLt (lowSortedIndex d i) rfl j.val j.isLt
  · intro x hx;exact (old x hx).trans (congrFun mem x)
end NLARootBatch.MomentConstruction
end
