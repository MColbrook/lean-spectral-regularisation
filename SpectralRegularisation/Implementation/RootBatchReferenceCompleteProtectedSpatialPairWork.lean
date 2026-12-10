module

public import SpectralRegularisation.Implementation.RootBatchReferenceProtectedSpatialPairWork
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
theorem protected_complete_spatial_pair {n r l d p τ F G:ℕ}(ks:List ℕ)(D:SourceData n r l)(lv:Fin n→ℕ)(R:Bool→ℕ→ℕ→ℂ)
    (a:MachineState)(pc:a.pc=0)(words:SpatialBankWords n d τ p a)(hd:d≤n)(order:2≤n)
    (src:SourceView n lv D.X₀ D.W₀ D.eigenvals F a)(num:NumeratorInputs D G a)(oldG:G≤a.indices 31)
    (radii:∀side i,‖sortedLowPole D lv side d i‖≤2)(banks:∀side,IntegerGramBank n d p (R side) (a.indices (mantissaPort side)) a):
    let k:=n-d
    let T:=τ+14
    let B:=a.indices 31
    let C:=directoryWordCount T k
    let cost:=fun side=>staticSideBudget n k T (momentPackingBits n p) (∑i∈Finset.range k,rowPriceAt D side lv (d+i))+10
    let extra:=fun side=>staticCacheAdded k (numeratorWidth side r l) T+queryAdded k (numeratorWidth side r l) T
    ∃t f,execute (guardedSpatialPair ks) t a=some f ∧ Halted (guardedSpatialPair ks) f ∧ t≤11+(cost false+1+cost true)+7*(safeSpatialGuards ks).length ∧
      (∀side:Bool,ResidentSpatialSide side (sortedLowPole D lv side d) p T (B+2*C) (B+(if side then C else 0)) (R side) f) ∧
      SourceView n lv D.X₀ D.W₀ D.eigenvals F f ∧ NumeratorInputs D G f ∧ SpatialBankWords n d τ p f ∧
      f.indices 190520=B ∧ f.indices 190523=B+C ∧ f.indices 190522=k ∧ B+2*C≤f.indices 31 ∧
      (∀i,i<B → f.memory i=a.memory i) ∧
      (∀i∈staticCarry,i<194000 → i∉[190520,190522,190523] → f.indices i=a.indices i) ∧
      (∀i∈staticCarry,f.registers i=a.registers i) ∧ f.indices 31≤B+2*C+extra false+extra true ∧ (∀i∈safeSpatialGuards ks,f.indices i=a.indices i ∧ f.registers i=a.registers i):=by
  intro k T B C cost extra
  obtain ⟨t,f,first,hf,fee,res,view,input,wf,right,left,size,room,old,idx,regs,cap⟩:=
    allocate_both_saved_spatial_sides D lv R a pc words hd order src num oldG radii banks
  have reset:({a with pc:=0}:MachineState)=a:=by cases a;simpa using pc.symm
  obtain ⟨g,run,hg,mem,outs,preserved,fixed⟩:=protect_spatial_pair (a:=a) ks (by simpa only [reset] using first) hf
  have top:g.indices 31=f.indices 31:=outs _ (by decide)
  have oldPrefix(i:ℕ)(hi:i<B):g.memory i=a.memory i:=(congrFun mem i).trans (old i hi)
  have fromInput(i:ℕ)(hi:i∈staticCarry)(lt:i<194000)(safe:i∉[190520,190522,190523]):g.indices i=a.indices i:=by
    by_cases keep:i∈safeSpatialGuards ks
    · exact (preserved _ keep).1
    · exact ((fixed _ (by omega) keep).1).trans (idx _ hi lt safe)
  have rf(i:ℕ)(hi:i∈staticCarry):g.registers i=a.registers i:=by
    by_cases keep:i∈safeSpatialGuards ks
    · exact (preserved _ keep).2
    · have lo:∀v∈staticCarry,v<220000:=by decide +kernel
      exact ((fixed _ (lo _ hi) keep).2).trans (regs i hi)
  have after:a.indices 31≤g.indices 31:=(Nat.le_add_right _ _).trans (room.trans_eq top.symm)
  have v:SourceView n lv D.X₀ D.W₀ D.eigenvals F g:=by
    apply src.transport (src.live.trans after) (fun i hi=>oldPrefix i (Nat.lt_of_lt_of_le hi src.live))
    intro i hi;apply fromInput i <;>simp only [staticCarry,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢ <;>omega
  have nn:NumeratorInputs D G g:=by
    apply NumeratorInputs.transport (g:=g) num (fun i hi=>oldPrefix i (Nat.lt_of_lt_of_le hi oldG))
    intro i hi;apply fromInput i <;>simp only [staticCarry,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢ <;>omega
  have sc:SpatialBankWords n d τ p g:=
    ⟨(fromInput _ (by decide) (by decide) (by decide)).trans words.dimension,(fromInput _ (by decide) (by decide) (by decide)).trans words.cutoff,
      (fromInput _ (by decide) (by decide) (by decide)).trans words.requested,(fromInput _ (by decide) (by decide) (by decide)).trans words.threshold,
      (fromInput _ (by decide) (by decide) (by decide)).trans words.depth,(fromInput _ (by decide) (by decide) (by decide)).trans words.terms,
      (fromInput _ (by decide) (by decide) (by decide)).trans words.width,(fromInput _ (by decide) (by decide) (by decide)).trans words.bits,
      (rf _ (by decide)).trans words.mesh,(rf _ (by decide)).trans words.shift,(rf _ (by decide)).trans words.radix⟩
  refine ⟨_,g,?_,hg,Nat.add_le_add_right fee _,?_,v,nn,sc,(outs _ (by decide)).trans right,(outs _ (by decide)).trans left,
    (outs _ (by decide)).trans size,room.trans_eq top.symm,oldPrefix,fromInput,rf,top.le.trans cap,preserved⟩
  · simpa only [reset] using run
  · intro side;apply (res side).transport top.ge (fun i _ _=>congrFun mem i) (fun i _ _=>congrFun mem i)
    intro u v hit;exact outs _ (saved_ports_are_spatial_outputs side hit)
end NLARootBatch.MomentGeometry
end
