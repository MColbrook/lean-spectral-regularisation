module

public import SpectralRegularisation.Implementation.RootAssemblyQRPhysicalTraversalWork
public import SpectralRegularisation.Implementation.RootAssemblyQRObservedColumnInputsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedBankSourceLoadWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.Packed

def referenceLoadTime {n:ℕ} (levels:Fin n→ℕ) (W:CMatrix n) (i:Fin n):ℕ:=
  136+83*n+3*NLARootRealDyadicCount.ceiling (rowLength W (sortedPermutation levels i))+
    11*(Nat.clog 2 ((sortedPermutation levels i).val+1)+Nat.clog 2 (2^orderedLevel levels i+1))

theorem source_view_stable {n F packed:ℕ} (levels:Fin n→ℕ) (X W:CMatrix n) (poles:Fin n→ℂ) (early:F≤packed):
    ViewStable (SourceView n levels X W poles F) packed:=by
  intro a f src front mem addrs
  exact src.transport (src.live.trans front) (fun i below=>mem i (below.trans_le early)) addrs

theorem actual_sorted_loader {n F packed:ℕ} (left:Bool) (levels:Fin n→ℕ) (X W:CMatrix n) (poles:Fin n→ℂ):
    ActualQRLoader (columnProgram left) (fun i=>observedSource left X W (sortedPermutation levels i)) (orderedLevel levels)
      (SourceView n levels X W poles F) packed (referenceLoadTime levels W):=by
  intro i Q R a pc head
  obtain ⟨t,f,run,halt,col,src,dense,loc,order,any,_,time⟩:=load_sorted_for_bank left i head.source pc head.dim head.rank head.dense head.place head.above
  have word:=sorted_qr_input_eq left levels a i f col
  rw [head.source.physical_right,head.source.physical_left] at word
  have room:=head.place.room
  refine ⟨t,f,run,halt,time,⟨src,col.dimension,col.rank,fun j prev=>any _ (head.prior j prev),loc,order,dense⟩,col.bits,?_,col.span.le,?_⟩
  · exact word
  · rw [col.destination]
    cases left <;> simp <;> omega
end NLARootMixedQR
end
