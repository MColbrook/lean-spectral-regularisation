module

public import SpectralRegularisation.Implementation.RootBatchReferenceActualStaticWindowsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRawSpatialWordsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCarryStaticSpatialWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.LaneGuard NLARootBatch.MomentConstruction NLARootBatch.ReferenceTransport
  NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.Packed NLARootBatch.LocalTarget NLABalancedRecoveryStageSequence
open scoped BigOperators
def staticCacheAdded (k width T:ℕ):ℕ:=2*(k*width)+2*k+k*pathSize T+(T+1)*levelStorageWords k+(T+1)*(3*(k*k)+19686*k)
theorem bounded_original_static_windows {n r l d p floor τ F G:ℕ}(D:SourceData n r l)(levels:Fin n→ℕ)(side:Bool)(R:ℕ→ℕ→ℂ)
    (a:MachineState)(pc:a.pc=0)(words:SpatialBankWords n d τ p a)(hd:d≤n)(order:2≤n)
    (src:SourceView n levels D.X₀ D.W₀ D.eigenvals F a)(num:NumeratorInputs D G a)
    (prefixF:F≤a.indices (gramDirectoryPort side))(prefixG:G≤a.indices (gramDirectoryPort side))
    (rad:∀i,‖sortedLowPole D levels side d i‖≤2)(bank:IntegerGramBank n d p R (a.indices (mantissaPort side)) a)
    (before:a.indices (mantissaPort side)+2*((n-d)*(n-d))≤a.indices (gramDirectoryPort side))
    (finish:slotEnd (a.indices (gramDirectoryPort side)) (τ+14+1) (n-d)≤floor)(room:floor≤a.indices 31)(count:a.indices 190522=n-d):
    let k:=n-d
    let dir:=a.indices (gramDirectoryPort side)
    let T:=τ+14
    ∃t f,execute (carryStatic (cacheSortedSource side)) t a=some f ∧ Halted (carryStatic (cacheSortedSource side)) f ∧
      t≤(23+∑j∈Finset.range k,rowPriceAt D side levels (d+j))+1+
        (pathLevelClock k T+4*Nat.clog 2 (k+1)+27+(T+1)*(spatialLevelTime k (momentPackingBits n p)+9))+7*staticCarry.length ∧
      StoredAtlasWindows p T floor dir (f.indices 31) (sortedLowPole D levels side d) R f.memory ∧
      SourceView n levels D.X₀ D.W₀ D.eigenvals F f ∧ NumeratorInputs D G f ∧
      (∀i∈staticCarry,f.indices i=a.indices i ∧ f.registers i=a.registers i) ∧ a.indices 31≤f.indices 31 ∧
      (∀z,z<a.indices 31 → z<dir ∨ slotEnd dir (T+1) k≤z → f.memory z=a.memory z) ∧ f.indices 31≤a.indices 31+staticCacheAdded k (numeratorWidth side r l) T:=by
  intro k dir T
  have begin:dir≤a.indices 31:=(Nat.le_add_right _ _).trans (finish.trans room)
  obtain ⟨u,g,go,hg,bill,cap,_,_,old,grow,w⟩:=static_windows_from_original_rows D levels side R a pc words.dimension
    words.cutoff hd words.depth src num (prefixG.trans begin) rad order bank before finish room words.width words.bits words.shift words.radix count
  obtain ⟨f,ex,hf,mem,keep,_,front⟩:=carry_static pc go hg
  have grows:a.indices 31≤f.indices 31:=grow.trans front.symm.le
  have w':StoredAtlasWindows p T floor dir (f.indices 31) (sortedLowPole D levels side d) R f.memory:=
    w.copy front.symm.le (fun i _ _=>congrFun mem i) (fun i _ _=>congrFun mem i)
  have hold(z:ℕ)(lo:z<a.indices 31)(away:z<dir ∨ slotEnd dir (T+1) k≤z):f.memory z=a.memory z:=(congrFun mem z).trans (old z lo away)
  have sv:SourceView n levels D.X₀ D.W₀ D.eigenvals F f:=by
    apply src.transport (src.live.trans grows) (fun i hi=>hold i (hi.trans_le src.live) (Or.inl (hi.trans_le prefixF)))
    intro i hi;apply (keep i ?_).1
    simp only [staticCarry,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;omega
  have nu:NumeratorInputs D G f:=by
    apply num.transport (fun i hi=>hold i (hi.trans_le (prefixG.trans begin)) (Or.inl (hi.trans_le prefixG)))
    intro i hi;apply (keep i ?_).1
    simp only [staticCarry,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;omega
  refine ⟨_,f,ex,hf,Nat.add_le_add_right bill (7*staticCarry.length),w',sv,nu,keep,grows,hold,?_⟩
  rw [front];simpa only [staticCacheAdded,Nat.add_assoc] using cap
end NLARootBatch.MomentGeometry
end
