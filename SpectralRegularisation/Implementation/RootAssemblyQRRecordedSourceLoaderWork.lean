module

public import SpectralRegularisation.Implementation.RootAssemblyQRConcreteSourceLoaderWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.Packed

def RecordedSource {n:ℕ} (levels:Fin n→ℕ) (X W:CMatrix n) (poles:Fin n→ℂ) (frozen packed:ℕ)
    (reference:ℕ→ℝ) (s:MachineState):Prop:=SourceView n levels X W poles frozen s ∧ ∀ z:ℕ,z<packed → s.memory z=reference z

theorem recorded_source_stable {n frozen packed:ℕ} (levels:Fin n→ℕ) (X W:CMatrix n) (poles:Fin n→ℂ) (early:frozen≤packed) (reference:ℕ→ℝ):
    ViewStable (RecordedSource levels X W poles frozen packed reference) packed:=by
  intro a f known room mem hi
  exact ⟨source_view_stable levels X W poles early a f known.1 room mem hi,fun z hz=>(mem z hz).trans (known.2 z hz)⟩

theorem actual_recorded_loader {n frozen packed:ℕ} (left:Bool) (levels:Fin n→ℕ) (X W:CMatrix n) (poles:Fin n→ℂ) (reference:ℕ→ℝ):
    ActualQRLoader (columnProgram left) (fun i=>observedSource left X W (sortedPermutation levels i)) (orderedLevel levels)
      (RecordedSource levels X W poles frozen packed reference) packed (referenceLoadTime levels W):=by
  intro i Q R a pc head
  obtain ⟨t,f,run,halt,col,src,dense,loc,order,any,_,time⟩:=load_sorted_for_bank left i head.source.1 pc head.dim head.rank head.dense head.place head.above
  have word:=sorted_qr_input_eq left levels a i f col
  rw [head.source.1.physical_right,head.source.1.physical_left] at word
  have room:=head.place.room
  have old:RecordedSource levels X W poles frozen packed reference f:=⟨src,fun addr h=>(col.prefix_memory addr (by omega)).trans (head.source.2 addr h)⟩
  refine ⟨t,f,run,halt,time,⟨old,col.dimension,col.rank,fun j prev=>any _ (head.prior j prev),loc,order,dense⟩,col.bits,word,col.span.le,?_⟩
  rw [col.destination]
  cases left <;> simp <;> omega
end NLARootMixedQR
end
