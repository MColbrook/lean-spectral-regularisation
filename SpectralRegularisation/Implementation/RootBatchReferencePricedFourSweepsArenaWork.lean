module

public import SpectralRegularisation.Implementation.RootBatchReferencePricedOriginalSourcesWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFourOriginalSweepsArenaWork
public import SpectralRegularisation.Implementation.RootBatchReferenceAllOriginalSourcesWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedRPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.TriangularPreparation NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
  NLARootBatch.GroupDriver NLARootBatch.ReferencePrecision NLARootLocalStagePotential NLARootIndividualReference NLAIndividualReferenceSelector
  NLABalancedRecoveryStageSequence

theorem priced_original_group_sources_with_arena {p : Parameters} {r l F G j : ℕ} {A base : CMatrix p.n}
    {checkpoint ready selected : MachineState} (obs : RoundObservation p A base j checkpoint ready selected)
    (flag : selected.indices 114016=2) (D : SourceData p.n r l) (matchW : D.W₀=physicalW p.n checkpoint)
    (rs:r≤p.n) (ls:l≤p.n) (triangle : Bool→ℕ→ℕ→ℂ) (a : MachineState) (pc : a.pc=0) :
    let levels:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel levels
    let N:=groupCount lev
    let R:=a.indices 183040
    let L:=a.indices 183041
    let floor:=a.indices 183049
    a.indices 178100=p.n → a.indices 180012=N →
    F≤R → G≤R → R+21*N≤L →
    SourceView p.n levels D.X₀ D.W₀ D.eigenvals F a → NumeratorInputs D G a →
    (∀ side,RDirectoryReady lev side (triangle side) a) →
    ∃ (time : ℕ) (f : MachineState),execute allReferenceGroupSources time a=some f ∧ Halted allReferenceGroupSources f ∧
      time≤600000*p.n^2*p.L+sideCost p.n p.L r+sideCost p.n p.L l+3 ∧ f.indices 31≤a.indices 31+420*(N*(p.n+1)^2) ∧ a.indices 31≤f.indices 31 ∧
      (∀ side (g : Fin N),cachedR lev (triangle side) g floor (f.indices 31) (if side then L else R) f.memory ∧
        OriginalReadableThin side D levels ((if side then L else R)+21*g.val) (runStart lev g) (groupSize lev g)
          (2^groupLevel lev g) floor (f.indices 31) f.memory) ∧
      (∀ x,x<a.indices 31 → (∀ side : Bool,x<(if side then L else R) ∨ (if side then L else R)+21*N≤x) →
        f.memory x=a.memory x) := by
  intro levels lev N R L floor dim count FV GV order view num info
  obtain ⟨time,out,run,halt,cost,area,grow,cache,frame⟩:=build_all_original_group_sources_with_arena obs flag D matchW rs ls triangle a pc
    dim count FV GV order view num info
  let one:=(∑ g∈Finset.range N,actualRPrice lev g)+2*N+4
  have bound:one≤300000*p.n^2*p.L:=observed_r_traversal_price obs flag
  change time≤2*one+sideCost p.n p.L r+sideCost p.n p.L l+3 at cost
  have price : 2*one≤600000*p.n^2*p.L:=by nlinarith only [bound]
  exact ⟨time,out,run,halt,by omega,area,grow,cache,frame⟩
end NLARootBatch.ReferenceTransport
end
