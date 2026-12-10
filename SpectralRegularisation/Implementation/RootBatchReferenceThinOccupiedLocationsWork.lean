module

public import SpectralRegularisation.Implementation.RootBatchReferenceThinGenuineLocationsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedOccupiedNumeratorWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedSourceFactorEndWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.PrecisionGroups
  NLARootBatch.OccupiedGroups NLARootIndividualReference NLARootBatch.ReferencePrecision NLABalancedRecoveryStageSequence
  NLARootLocalStagePotential NLAIndividualReferenceSelector



/-- Starting with a genuine stored source and the actual group directory
record at an observed precision, build the original rows, measure their
scales, compute the thin factors, and pack both planes. -/
theorem occupied_factor_with_locations {p : Parameters} {r l F G : ℕ} (D : SourceData p.n r l)
    (ready : MachineState) (left : Bool) :
    let levels:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel levels
    ∀ (g : Fin (groupCount lev)) (s : MachineState), s.pc=0 → s.indices 178100=p.n → s.indices 181220=g.val →
      StoredRun lev (s.indices 180013) g s.memory →
      SourceView p.n levels D.X₀ D.W₀ D.eigenvals F s → NumeratorInputs D G s → G≤s.indices 31 →
      let start:=runStart lev g
      let size:=groupSize lev g
      let bits:=2^(groupLevel lev g)
      let matrix:=s.indices 31
      let poles:=matrix+2*(size*numeratorWidth left r l)
      ∃ (t v : ℕ) (panel a f : MachineState) (q : ℕ) (U : ℕ→ℕ→ℂ),
        execute (occupiedNumeratorProgram left) t s=some panel ∧ Halted (occupiedNumeratorProgram left) panel ∧
        execute (rawNumeratorPackingArgs left) (9*bits+55) {panel with pc:=0}=some a ∧
        execute (occupiedFactorProgram left) (t+1+v) s=some f ∧ Halted (occupiedFactorProgram left) f ∧
        FactoredNumerator left D levels start size matrix poles bits q U a f ∧ NLARootBatch.Packed.ThinLocations matrix f ∧
        (∀ x, x<matrix → f.memory x=s.memory x) ∧
        t≤15+directoryReadPrice lev g+∑ j∈Finset.range size,rowPriceAt D left levels (start+j) ∧
        v≤9*bits+56+2200*(size+1)*(numeratorWidth left r l+1)^2+
          2*(size*q*(7*(26*bits)+26)+4*size+q*(15*size+12)+34)+2 := by
  intro levels lev g s pc dim number row view raw fresh start size bits matrix poles
  obtain ⟨t,h,first,stop,rows,prior,mat,nodes,top,count,encoded,_,operands,cost⟩:=
    occupied_numerator_block left levels g s pc dim number row view raw fresh
  let c : MachineState:={h with pc:=0}
  change h.indices 31=poles+2*size at top
  have roomM : matrix+2*(size*numeratorWidth left r l)≤c.indices 31 := by
    change poles≤h.indices 31;rw [top];exact Nat.le_add_right ..
  have roomP : poles+2*size≤c.indices 31:=top.ge
  have floor:=observed_group_bit_budget p ready g
  obtain ⟨v,a,f,q,U,prep,_,ex,hf,factors,keep,price⟩:=
    pack_genuine_numerator left levels c rfl (by have:=p.order;omega) floor count encoded
      (numerator_width operands left) mat nodes roomM roomP rows
  have width : c.indices (rowWidthPort left)=numeratorWidth left r l:=numerator_width operands left
  have rawSpan : c.indices 181230+2*(c.indices 133022*c.indices (rowWidthPort left))≤c.indices 31 := by
    rw [show c.indices 181230=matrix from mat,show c.indices 133022=size from count,width]
    exact roomM
  have freshLoc:=pack_genuine_locations left p.n bits c f rfl v (by have:=p.order;omega) floor encoded rawSpan ex hf
  have lower : matrix≤c.indices 31 := (show matrix≤poles from Nat.le_add_right ..).trans roomM
  have code:=execute_sequence _ _ _ _ _ _ _ first stop ex
  refine ⟨t,v,h,a,_,q,U,first,stop,prep,code,halted_sequence _ _ _ hf,?_,?_,?_,cost,price⟩
  · exact ⟨factors.raw,factors.size,factors.rank,factors.width,factors.source_ptr,factors.pole_ptr,factors.small,
      factors.left_span,factors.thin_span,factors.exceptional_span,factors.pole_span,factors.basis,factors.factors,
      factors.planes,factors.tables_live,factors.conditioned⟩
  · exact ⟨lower.trans freshLoc.u,lower.trans freshLoc.h,fun p=>lower.trans (freshLoc.col p),fun p=>lower.trans (freshLoc.bias p)⟩
  · intro x hx
    have lm : matrix≤poles:=Nat.le_add_right ..
    have lo : x<c.indices 31:=hx.trans_le (lm.trans roomM)
    exact (keep x lo).trans (prior x hx)
end NLARootBatch.ReferenceTransport
end
