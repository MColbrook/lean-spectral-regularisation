module

public import SpectralRegularisation.Implementation.RootBatchPackedNumeratorWorkspaceWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedSourceFactorEndWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.PrecisionGroups
  NLARootBatch.OccupiedGroups NLARootIndividualReference NLARootBatch.ReferencePrecision NLABalancedRecoveryStageSequence
  NLARootLocalStagePotential NLAIndividualReferenceSelector

theorem occupied_factor_space {p : Parameters} {r l F G : ℕ} (D : SourceData p.n r l)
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
      ∀{t f},execute (occupiedFactorProgram left) t s=some f → Halted (occupiedFactorProgram left) f →
        f.indices 31≤poles+2*size+NLARootBatch.Packed.thinFactorWords size (numeratorWidth left r l) := by
  intro levels lev g s pc dim number row view raw fresh start size bits matrix poles total f0 run0 halt0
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
  have code:=execute_sequence _ _ _ _ _ _ _ first stop ex
  have eq:f0=relocateState (occupiedNumeratorProgram left).length f:=(execute_halted_trace_unique _ _ _ _ _ _ run0 code halt0 (halted_sequence _ _ _ hf)).2
  have bound:=pack_numerator_workspace left c f rfl (by have:=p.order;omega) floor count encoded (numerator_width operands left) (by change h.indices 181230+_≤_;rw [mat];exact roomM) ex hf
  rw [eq]
  change f.indices 31≤_
  change f.indices 31≤h.indices 31+_ at bound
  rwa [top] at bound
end NLARootBatch.ReferenceTransport
end
