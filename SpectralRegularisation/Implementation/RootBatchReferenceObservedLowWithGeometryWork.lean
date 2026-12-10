module

public import SpectralRegularisation.Implementation.RootBatchReferenceCarryStaticSpatialWork
public import SpectralRegularisation.Implementation.RootBatchReferencePublishCurrentAtlasWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentBothLowTargetFamiliesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.LaneGuard NLARootBatch.MomentConstruction NLARootBatch.ReferenceTransport
  NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.Packed NLARootBatch.LocalTarget NLABalancedRecoveryStageSequence
  NLARootLocalStagePotential NLARootIndividualReference NLAIndividualReferenceSelector NLARootBatch.ReferencePrecision NLARootGeneralCandidate
open NLARootBatch.Gather
def lowGeometryPorts:List ℕ:=staticCarry++sourceGeometryPorts++[113707,140017,187480,187481,187500,187530,187531,187532,187533]
theorem low_geometry_small(i:ℕ)(h:i∈lowGeometryPorts):i<220000:=by
  simp only [lowGeometryPorts,List.mem_append] at h
  rcases h with (h|h)|h
  · exact carry_small i h
  · simp only [sourceGeometryPorts,List.mem_cons,List.not_mem_nil,or_false] at h;omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h;omega
def measuredLowWithGeometry:=protect bothLowTargetFamilies lowGeometryPorts
theorem compute_low_with_geometry {p:Parameters}{A base:CMatrix p.n}{j r l d F G:ℕ}{b ready sel:MachineState}
    (obs:RoundObservation p A base j b ready sel)(flag:sel.indices 114016=2)(D:SourceData p.n r l)
    (mw:D.W₀=physicalW p.n b)(z:Fin p.n→ℂ)(pick:Selected D z)(s:MachineState)(pc:s.pc=0)
    (dim:s.indices 180000=p.n)(cut:s.indices 185150=d)(hd:d≤p.n)(num:NumeratorInputs D G s)
    (live:G≤s.indices 31)(raw:AbsoluteAdjugateSources D z pick s):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    SourceView p.n levels D.X₀ D.W₀ D.eigenvals F s →
    ∃ (t:ℕ) (f:MachineState) (rank:Bool→ℕ) (origin:Bool→MachineState),
      execute measuredLowWithGeometry t s=some f ∧ Halted measuredLowWithGeometry f ∧
      t≤observedLowPrice p.n p.L r+observedLowPrice p.n p.L l+1+7*lowGeometryPorts.length ∧
      (∀ side,LowStoredAt D levels side d z pick (rank side) (origin side) f) ∧
      s.indices 31≤f.indices 31 ∧ (∀i,i<s.indices 31 → f.memory i=s.memory i) ∧
      ∀i∈lowGeometryPorts,f.indices i=s.indices i ∧ f.registers i=s.registers i:=by
  intro levels view
  obtain ⟨u,g,ranks,origins,op,hg,bill,both,_,_,_,grow,old,_,_⟩:=observed_both_low_target_families obs flag D mw z pick s pc dim cut hd num live raw view
  have zero:({s with pc:=0}:MachineState)=s:=by cases s;simpa using pc.symm
  obtain ⟨f,run,hf,mem,ix,re⟩:=protect_many (s:=s) (by rwa [zero]) hg lowGeometryPorts low_geometry_small
  rw [zero] at run
  have front:f.indices 31=g.indices 31:=by simpa [show 31∉lowGeometryPorts by decide] using ix 31 (by decide)
  have ports(side:Bool)(j:ℕ)(bound:j≤4):f.indices (lowSlotBase side+j)=g.indices (lowSlotBase side+j):=by
    have range:lowSlotBase side+j<220000:=by cases side <;>simp [lowSlotBase] <;>omega
    have no:lowSlotBase side+j∉lowGeometryPorts:=by cases side <;>interval_cases j <;>decide
    simpa [no] using ix (lowSlotBase side+j) range
  refine ⟨_,f,ranks,origins,run,hf,Nat.add_le_add_right bill _,?_,grow.trans front.symm.le,?_,?_⟩
  · intro side;exact (both side).transport front.symm.le (fun i _=>congrFun mem i) (ports side)
  · intro i hi;exact (congrFun mem i).trans (old i hi)
  · intro i hi;exact ⟨by simpa [hi] using ix i (low_geometry_small i hi),by simpa [hi] using re i (low_geometry_small i hi)⟩
end NLARootBatch.MomentGeometry
end
