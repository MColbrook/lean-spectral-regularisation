module

public import SpectralRegularisation.Implementation.RootBatchReferenceLowTargetsArenaWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentLowNumeratorTargetsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentLowNumeratorPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate NLARootBatch.ReferenceTransport
  NLARootBatch.Gather NLARootBatch.PrecisionGroups NLARootBatch.ReferencePrecision
  NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector
open scoped BigOperators

theorem observed_low_price_and_arena {p:Parameters} {A base:CMatrix p.n} {j r l d F G:ℕ}
    {b ready selected:MachineState} (obs:RoundObservation p A base j b ready selected) (flag:selected.indices 114016=2)
    (D:SourceData p.n r l) (matchW:D.W₀=physicalW p.n b) (side:Bool) (z:Fin p.n→ℂ) (pick:Selected D z)
    (s:MachineState) (pc:s.pc=0) (dim:s.indices 180000=p.n) (cut:s.indices 185150=d) (hd:d≤p.n)
    (input:NumeratorInputs D G s) (fresh:G≤s.indices 31) (raw:AbsoluteAdjugateSources D z pick s):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let w:=numeratorWidth side r l
    SourceView p.n levels D.X₀ D.W₀ D.eigenvals F s →
    ∃t f k,execute (lowNumeratorTargetProgram side) t s=some f ∧ Halted (lowNumeratorTargetProgram side) f ∧
      t≤87+23*p.n*w+106*p.n+4519*p.n*p.L+2400*(p.n+1)*(w+1)^2 ∧
      f.indices 31≤s.indices 31+lowTargetsAdded p.n d w ∧ LowFactorTargets D levels side d z pick k f ∧ s.indices 31≤f.indices 31 ∧
      (∀ x,x<s.indices 31 → f.memory x=s.memory x) ∧ f.indices 186215=s.indices 186215 ∧
      f.indices 186230=s.indices 186230 ∧ f.indices 186231=s.indices 186231:=by
  intro levels w view
  obtain ⟨t,f,k,go,hf,cost,space,targets,rest⟩:=low_targets_with_arena D levels side z pick s pc dim cut hd view input fresh raw
  have sum:=low_row_price obs flag D matchW side d hd
  change (∑ i∈Finset.range (p.n-d),rowPriceAt D side levels (d+i))≤23*p.n*w+106*p.n+4519*p.n*p.L at sum
  change t≤87+(∑ i∈Finset.range (p.n-d),rowPriceAt D side levels (d+i))+2400*(p.n+1)*(w+1)^2 at cost
  exact ⟨t,f,k,go,hf,by omega,space,targets,rest⟩
end NLARootBatch.MomentConstruction
end
