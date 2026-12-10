module

public import SpectralRegularisation.Implementation.RootBatchReferenceBothSavedSpatialSidesWork
public import SpectralRegularisation.Implementation.RootBatchReferencePrepareOriginalSpatialSideWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialDirectoryReserveWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1400000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.ReferenceTransport
  NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.Packed NLARootBatch.LocalTarget NLABalancedRecoveryStageSequence NLANaturalIndexCode
open scoped BigOperators
def allocateBothSavedSpatialSides:=sequenceProgram (program allocateGramDirectories) bothSavedSpatialSides
theorem allocate_both_saved_spatial_sides {n r l d p τ F G:ℕ}(D:SourceData n r l)(lv:Fin n→ℕ)(R:Bool→ℕ→ℕ→ℂ)
    (a:MachineState)(pc:a.pc=0)(words:SpatialBankWords n d τ p a)(hd:d≤n)(order:2≤n)
    (src:SourceView n lv D.X₀ D.W₀ D.eigenvals F a)(num:NumeratorInputs D G a)(oldG:G≤a.indices 31)
    (radii:∀side i,‖sortedLowPole D lv side d i‖≤2)(banks:∀side,IntegerGramBank n d p (R side) (a.indices (mantissaPort side)) a):
    let k:=n-d
    let T:=τ+14
    let B:=a.indices 31
    let C:=directoryWordCount T k
    let cost:=fun side=>staticSideBudget n k T (momentPackingBits n p) (∑i∈Finset.range k,rowPriceAt D side lv (d+i))+10
    let extra:=fun side=>staticCacheAdded k (numeratorWidth side r l) T+queryAdded k (numeratorWidth side r l) T
    ∃t f,execute allocateBothSavedSpatialSides t a=some f ∧ Halted allocateBothSavedSpatialSides f ∧ t≤11+(cost false+1+cost true) ∧
      (∀side:Bool,ResidentSpatialSide side (sortedLowPole D lv side d) p T (B+2*C) (B+(if side then C else 0)) (R side) f) ∧
      SourceView n lv D.X₀ D.W₀ D.eigenvals F f ∧ NumeratorInputs D G f ∧ SpatialBankWords n d τ p f ∧
      f.indices 190520=B ∧ f.indices 190523=B+C ∧ f.indices 190522=k ∧ B+2*C≤f.indices 31 ∧
      (∀i,i<B → f.memory i=a.memory i) ∧
      (∀i∈staticCarry,i<194000 → i∉[190520,190522,190523] → f.indices i=a.indices i) ∧
      (∀i∈staticCarry,f.registers i=a.registers i) ∧ f.indices 31≤B+2*C+extra false+extra true:=by
  intro k T B C cost extra
  let h:=run allocateGramDirectories a
  let h0:MachineState:={h with pc:=0}
  obtain ⟨go,hg,size,right,left,front,mem,re,ix⟩:=allocate_gram_directories a pc k T words.width words.depth
  have fields(i:ℕ)(hi:i∈staticCarry)(safe:i∉[190520,190522,190523]):h0.indices i=a.indices i:=by
    apply ix
    simp only [staticCarry,List.mem_cons,List.not_mem_nil,or_false] at hi safe
    simp [allocateGramDirectories,destination];omega
  have begin:a.indices 31≤h0.indices 31:=by rw [show h0.indices 31=B+2*C from front];exact Nat.le_add_right _ _
  have sw:SpatialBankWords n d τ p h0:=
    ⟨(fields _ (by decide) (by decide)).trans words.dimension,(fields _ (by decide) (by decide)).trans words.cutoff,
      (fields _ (by decide) (by decide)).trans words.requested,(fields _ (by decide) (by decide)).trans words.threshold,
      (fields _ (by decide) (by decide)).trans words.depth,(fields _ (by decide) (by decide)).trans words.terms,
      (fields _ (by decide) (by decide)).trans words.width,(fields _ (by decide) (by decide)).trans words.bits,
      (congrFun re _).trans words.mesh,(congrFun re _).trans words.shift,(congrFun re _).trans words.radix⟩
  have vp:SourceView n lv D.X₀ D.W₀ D.eigenvals F h0:=by
    apply src.transport (src.live.trans begin) (fun i _=>congrFun mem i)
    intro i z;apply fields i <;>simp only [staticCarry,List.mem_cons,List.not_mem_nil,or_false] at z ⊢ <;>omega
  have dp:NumeratorInputs D G h0:=by
    apply NumeratorInputs.transport (g:=h0) num (fun i _=>congrFun mem i)
    intro i z;apply fields i <;>simp only [staticCarry,List.mem_cons,List.not_mem_nil,or_false] at z ⊢ <;>omega
  have ptr(side:Bool):h0.indices (mantissaPort side)=a.indices (mantissaPort side):=by cases side <;>exact fields _ (by decide) (by decide)
  have both(side:Bool):IntegerGramBank n d p (R side) (h0.indices (mantissaPort side)) h0:=by
    rw [ptr];apply (banks side).copy begin (fun i _=>congrFun mem i)
  obtain ⟨u,f,go2,hf,fee,res,view,input,wf,keep,real,up,old,cap⟩:=
    both_saved_spatial_sides D lv R h0 rfl sw hd order vp dp src.live oldG radii both
      (fun side=>by rw [ptr];exact (banks side).span) right left front.ge size
  let out:=relocateState (program allocateGramDirectories).length f
  refine ⟨_,out,execute_sequence _ _ _ _ _ _ _ go hg go2,halted_sequence _ _ _ hf,Nat.add_le_add_left fee 11,?_,
    view.transport view.live (fun _ _=>rfl) (fun _ _=>rfl),input.transport (fun _ _=>rfl) (fun _ _=>rfl),
    ⟨wf.dimension,wf.cutoff,wf.requested,wf.threshold,wf.depth,wf.terms,wf.width,wf.bits,wf.mesh,wf.shift,wf.radix⟩,
    (keep _ (by decide) (by decide)).trans right,(keep _ (by decide) (by decide)).trans left,(keep _ (by decide) (by decide)).trans size,
    front.ge.trans up,fun i hi=>(old i hi).trans (congrFun mem i),fun i hi lo safe=>(keep i hi lo).trans (fields i hi safe),
    fun i hi=>(real i hi).trans (congrFun re i),?_⟩
  · intro side;exact (res side).transport (Nat.le_refl _) (fun _ _ _=>rfl) (fun _ _ _=>rfl) (fun _ _ _=>rfl)
  · change f.indices 31≤_;change f.indices 31≤h.indices 31+_+_ at cap;rw [front] at cap;exact cap
end NLARootBatch.MomentGeometry
end
