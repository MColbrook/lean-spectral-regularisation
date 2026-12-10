module

public import SpectralRegularisation.Implementation.RootAssemblyQRRecordedSourceLoaderWork
public import SpectralRegularisation.Implementation.RootAssemblyQRConcreteSourceLoaderWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.Packed

def ActualQRLoaderWithArena {n:ℕ} (code:Program) (x:Fin n→EuclideanSpace ℂ (Fin n)) (level:Fin n→ℕ)
    (view:MachineState→Prop) (packed:ℕ) (loadCost:Fin n→ℕ):Prop:=
  ∀ (i:Fin n) (Q:Matrix (Fin n) (Fin i.val) ℂ) (R:Matrix (Fin i.val) (Fin i.val) ℂ)
    (s:MachineState),s.pc=0 → QRHead level view packed s Q R →
    ∃ (t:ℕ) (f:MachineState),execute code t s=some f ∧ Halted code f ∧ t ≤ loadCost i ∧ f.indices 31≤s.indices 31+4*n ∧
      QRHead level view packed f Q R ∧ f.indices 178103=2^(level i) ∧
      qrWords f (f.indices 178120) n=x i ∧ f.indices 178120+2*n ≤ f.indices 31 ∧ packed+8*n ≤ f.indices 178120

theorem actual_recorded_loader_with_arena {n frozen packed:ℕ} (left:Bool) (levels:Fin n→ℕ) (X W:CMatrix n) (poles:Fin n→ℂ) (reference:ℕ→ℝ):
    ActualQRLoaderWithArena (columnProgram left) (fun i=>observedSource left X W (sortedPermutation levels i)) (orderedLevel levels)
      (RecordedSource levels X W poles frozen packed reference) packed (referenceLoadTime levels W):=by
  intro i Q R a pc head
  obtain ⟨t,f,run,halt,col,src,dense,loc,order,any,_,time⟩:=load_sorted_for_bank left i head.source.1 pc head.dim head.rank head.dense head.place head.above
  have word:=sorted_qr_input_eq left levels a i f col
  rw [head.source.1.physical_right,head.source.1.physical_left] at word
  have room:=head.place.room
  have old:RecordedSource levels X W poles frozen packed reference f:=⟨src,fun addr h=>(col.prefix_memory addr (by omega)).trans (head.source.2 addr h)⟩
  refine ⟨t,f,run,halt,time,?_,⟨old,col.dimension,col.rank,fun j prev=>any _ (head.prior j prev),loc,order,dense⟩,col.bits,word,col.span.le,?_⟩
  · have space:=col.span;rw [col.destination] at space;cases left <;> simp at space <;> omega
  · rw [col.destination]
    cases left <;> simp <;> omega
end NLARootMixedQR
end
