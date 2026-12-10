module

public import SpectralRegularisation.Implementation.RootBatchReferenceCanonicalSignedOperandsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootTerminalContinuation NLARootBatch.MomentConstruction NLARootBatch.ExactHead
  NLARootBatch.ReferenceTransport NLARootBatch.Proxy NLARootBatch.Packed NLARootBatch.ActualTrial
/-- The signed-state facts are phrased in its physically visible source. They can thus be
reused with any measured head/source view of the same halted output. -/
theorem signed_operands_on_halted_run {q w : ℕ} (sch : NLAFixedRankMatrix.Scheme q w) (hq : 2≤q)
    {p : Parameters} {A base : CMatrix p.n} {j t F G : ℕ} {s f : MachineState}
    (cp : IndividualCheckpoint p A base j s) (flag : s.indices 114016=2)
    (go : execute (originalStagedStaticBatch sch) t {s with pc:=0}=some f) (hf : Halted (originalStagedStaticBatch sch) f)
    {lv : Fin p.n→ℕ} {X W : CMatrix p.n} {vals : Fin p.n→ℂ} (src : SourceView p.n lv X W vals F f) (before : s.indices 31≤G) :
    StoredMatrix (X*diagonal vals*W) 120001 f ∧ f.indices 120001=s.indices 120001 ∧
      f.indices 120001+2*p.n*p.n≤G ∧ f.indices 118000=s.indices 118000 ∧
      f.indices 118000+2*p.n*p.n≤G ∧ physicalE p.n f=physicalE p.n s ∧
      ∀side:Bool,f.indices 183049≤f.indices (referenceSignCachePort side) ∧
        f.indices 183049≤f.indices (colSlot side) ∧ f.indices 183049≤f.indices (biasSlot side) :=by
  obtain ⟨_,_,_,_,_,g,out,_,run,stop,_,_,_,_,_,baseline,bptr,blive,eptr,elive,proxy,floor,late,_⟩ :=
    canonical_signed_operands sch hq cp flag
  have eq := (execute_halted_trace_unique _ _ _ _ _ _ go run hf stop).2
  subst out
  rw [src.physical_right,src.physical_poles,src.physical_left] at baseline
  refine ⟨baseline,bptr,blive.trans before,eptr,elive.trans before,proxy,?_⟩
  intro side
  exact ⟨floor.trans (late side).1,floor.trans (late side).2.1,floor.trans (late side).2.2⟩
end NLARootBatch.Log.Pack
end
