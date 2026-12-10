module

public import SpectralRegularisation.Implementation.RootAssemblyMomentIndexSetFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentLowNumeratorTargetsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 35000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLARealRegisterFrames NLAResolventTrueVectors NLARootGeneralCandidate
  NLARootBatch.Gather NLARootBatch.ReferenceTransport NLARootBatch.Packed
def lowStageFixedPorts:List ℕ:=[113711,113712,114003,114352,118000,120001,120002,120003,120004,180000,180012,180013,
  181210,181211,181212,181213,185150,185151,186203,186215,186230,186231,190302,190379]
def lowStageReserved (i:ℕ):Bool:=lowStageFixedPorts.contains i || decide (186000 ≤ i ∧ i < 186128) || decide (187430 ≤ i)
theorem low_stage_frame {a f:MachineState} {t:ℕ} (side:Bool) (go:execute (lowNumeratorTargetProgram side) t a=some f):
    (∀ i∈lowStageFixedPorts,f.indices i=a.indices i) ∧
    (∀ i:ℕ, 186000 ≤ i → i < 186128 → f.indices i=a.indices i ∧ f.registers i=a.registers i) ∧
    (∀ i:ℕ, 187430 ≤ i → f.indices i=a.indices i):=by
  have ok:avoidsIndexSet (lowNumeratorTargetProgram side) lowStageReserved:=by
    cases side <;>unfold avoidsIndexSet <;>decide +kernel
  have re:programRealWritesBelow (lowNumeratorTargetProgram side) 186000:=by
    cases side <;>unfold programRealWritesBelow <;>decide +kernel
  have frame (i:ℕ) (yes:lowStageReserved i=true):f.indices i=a.indices i:=index_set_frame _ _ ok go yes
  refine ⟨?_,?_,?_⟩
  · intro i hi;apply frame;simp [lowStageReserved,hi]
  · intro i lo hi;exact ⟨frame i (by simp [lowStageReserved,lo,hi]),execute_keeps_large_reals _ _ _ _ _ re go i lo⟩
  · intro i hi;apply frame;simp [lowStageReserved,hi]

theorem factor_targets_source_transport {n r l t F G:ℕ} {D:SourceData n r l} {levels:Fin n→ℕ} {z:Fin n→ℂ}
    {pick:Selected D z} {s f:MachineState} (side:Bool) (go:execute (lowNumeratorTargetProgram side) t s=some f)
    (growth:s.indices 31≤f.indices 31) (old:∀ x,x<s.indices 31 → f.memory x=s.memory x)
    (view:SourceView n levels D.X₀ D.W₀ D.eigenvals F s) (num:NumeratorInputs D G s) (fresh:G≤s.indices 31)
    (raw:AbsoluteAdjugateSources D z pick s):
    SourceView n levels D.X₀ D.W₀ D.eigenvals F f ∧ NumeratorInputs D G f ∧ AbsoluteAdjugateSources D z pick f:=by
  have ix:=(low_stage_frame side go).1
  have v:=view.transport (g:=f) (view.live.trans growth) (fun x hx=>old x (hx.trans_le view.live))
    (fun i hi=>ix i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;rcases hi with rfl|rfl|rfl|rfl|rfl <;> decide))
  have inputs:=num.transport (g:=f) (fun x hx=>old x (hx.trans_le fresh))
    (fun i hi=>ix i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;rcases hi with rfl|rfl|rfl|rfl <;> decide))
  refine ⟨v,inputs,⟨(ix _ (by decide)).trans raw.rightWidth,(ix _ (by decide)).trans raw.leftWidth,?_,?_,?_,?_⟩⟩
  · rw [ix 113711 (by decide)];exact raw.rawR.trans growth
  · rw [ix 113712 (by decide)];exact raw.rawL.trans growth
  · intro k i;rw [ix 113711 (by decide)];exact (matrix_entry_frame raw.rawR old k i).trans (raw.R k i)
  · intro i k;rw [ix 113712 (by decide)];exact (matrix_entry_frame raw.rawL old i k).trans (raw.L i k)
end NLARootBatch.MomentConstruction
end
