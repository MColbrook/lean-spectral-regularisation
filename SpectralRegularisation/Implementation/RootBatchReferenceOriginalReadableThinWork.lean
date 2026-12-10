module

public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalFactorSourceWork
public import SpectralRegularisation.Implementation.RootBatchReferenceThinFromIntervalWork
public import SpectralRegularisation.Implementation.RootBatchReferenceArchivedThinGroupWork
public import SpectralRegularisation.Implementation.RootBatchReferenceThinDataAfterRecordWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed

def OriginalReadableThin {n r l : ℕ} (left : Bool) (D : SourceData n r l) (levels : Fin n→ℕ)
    (slot start rows b floor front : ℕ) (mem : ℕ→ℝ) : Prop :=
  ∃ (matrix poles q : ℕ) (U : ℕ→ℕ→ℂ) (src packed written : MachineState),
    floor≤matrix ∧ matrix≤poles ∧ written.indices 31≤front ∧ src.indices 0=rows ∧ src.indices 1=numeratorWidth left r l ∧
    OriginalFactorSource left D levels start rows src ∧ ThinLocations matrix written ∧ (∀ k∈thinDataPorts,written.indices k=packed.indices k) ∧ ThinRecord slot b rows packed written ∧
    (∀ i,isThinOffset i → mem (slot+i)=written.memory (slot+i)) ∧
    FactoredNumerator left D levels start rows matrix poles b q U src {written with memory:=mem}

theorem OriginalReadableThin.install {n r l slot start rows b floor matrix poles q : ℕ} {left : Bool} {D : SourceData n r l}
    {levels : Fin n→ℕ} {U : ℕ→ℕ→ℂ} {src packed written : MachineState} (low : floor≤matrix) (p : matrix≤poles)
    (shape : src.indices 0=rows) (w : src.indices 1=numeratorWidth left r l) (origin : OriginalFactorSource left D levels start rows src) (loc : ThinLocations matrix written)
    (ports : ∀ k∈thinDataPorts,written.indices k=packed.indices k)
    (rec : ThinRecord slot b rows packed written) (cert : FactoredNumerator left D levels start rows matrix poles b q U src written) :
    OriginalReadableThin left D levels slot start rows b floor (written.indices 31) written.memory :=
  ⟨matrix,poles,q,U,src,packed,written,low,p,le_rfl,shape,w,origin,loc,ports,rec,fun _ _=>rfl,cert⟩

theorem OriginalReadableThin.transport {n r l slot start rows b floor front cap : ℕ} {left : Bool} {D : SourceData n r l}
    {levels : Fin n→ℕ} {mem next : ℕ→ℝ} (h : OriginalReadableThin left D levels slot start rows b floor front mem)
    (grow : front≤cap) (fields : ∀ i,isThinOffset i → next (slot+i)=mem (slot+i))
    (data : ∀ x,floor≤x → x<front → next x=mem x) :
    OriginalReadableThin left D levels slot start rows b floor cap next := by
  obtain ⟨matrix,poles,q,U,src,packed,written,lo,pol,high,r,w,origin,loc,ports,rec,wds,fac⟩:=h
  have old:ThinLocations matrix {written with memory:=mem}:=⟨loc.u,loc.h,loc.col,loc.bias⟩
  have upgraded:=fac.from_surviving_interval w old pol next (fun x hx top=>data x (lo.trans hx) (top.trans_le high))
  exact ⟨matrix,poles,q,U,src,packed,written,lo,pol,high.trans grow,r,w,origin,loc,ports,rec,
    fun i hi=>(fields i hi).trans (wds i hi),upgraded⟩
end NLARootBatch.ReferenceTransport
end
