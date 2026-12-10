module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentGramWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open scoped BigOperators
abbrev GridKey:=ℤ×ℤ

/-- All cells in the closed square of coordinate radius K about I.
The representation gives a direct finite list even for empty source sets. -/
def neighbors (K:ℕ) (I:GridKey):Finset GridKey:=
  Finset.univ.image (fun q:Fin (2*K+1)×Fin (2*K+1)=>
    (I.1-(K:ℤ)+(q.1.val:ℤ),I.2-(K:ℤ)+(q.2.val:ℤ)))

theorem mem_neighbors (K:ℕ) (I J:GridKey):
    J∈neighbors K I ↔ I.1-(K:ℤ)≤J.1 ∧ J.1≤I.1+K ∧ I.2-(K:ℤ)≤J.2 ∧ J.2≤I.2+K:=by
  classical
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,_,rfl⟩:=Finset.mem_image.mp h
    have hx:=x.isLt;have hy:=y.isLt
    dsimp
    omega
  · rintro ⟨lo,hi,lo',hi'⟩
    let x:=J.1-I.1+K
    let y:=J.2-I.2+K
    have hx:0≤x:=by dsimp [x];omega
    have hy:0≤y:=by dsimp [y];omega
    refine Finset.mem_image.mpr ⟨(⟨x.toNat,?_⟩,⟨y.toNat,?_⟩),Finset.mem_univ _,?_⟩
    · dsimp [x];omega
    · dsimp [y];omega
    · apply Prod.ext <;> dsimp [x,y] <;> omega

theorem neighbor_symm (K:ℕ) (I J:GridKey):J∈neighbors K I ↔ I∈neighbors K J:=by
  rw [mem_neighbors,mem_neighbors];omega

theorem neighbor_count (K:ℕ) (I:GridKey):(neighbors K I).card≤(2*K+1)^2:=by
  unfold neighbors
  have h:=Finset.card_image_le (s:=Finset.univ (α:=Fin (2*K+1)×Fin (2*K+1)))
    (f:=fun q:Fin (2*K+1)×Fin (2*K+1)=>(I.1-(K:ℤ)+(q.1.val:ℤ),I.2-(K:ℤ)+(q.2.val:ℤ)))
  simpa [pow_two] using h

def occupied {d:ℕ} (key:Fin d→GridKey):Finset GridKey:=Finset.univ.image key
def neighborhoodSources {d:ℕ} (K:ℕ) (key:Fin d→GridKey) (I:GridKey):Finset (Fin d):=
  Finset.univ.filter fun j=>key j∈neighbors K I

/-- Summing the lengths of all source lists costs only a fixed multiple
of the number of sources. Distinct source labels may occupy the same cell. -/
theorem total_neighborhood_lengths {d:ℕ} (K:ℕ) (key:Fin d→GridKey):
    ∑ I∈occupied key,(neighborhoodSources K key I).card≤d*(2*K+1)^2:=by
  classical
  have cells(j:Fin d):((occupied key).filter fun I=>key j∈neighbors K I).card≤(2*K+1)^2:=by
    apply (Finset.card_le_card (t:=neighbors K (key j)) ?_).trans (neighbor_count K (key j))
    intro I h;exact (neighbor_symm K I (key j)).mp (Finset.mem_filter.mp h).2
  calc
    _=∑ I∈occupied key,∑ j:Fin d,if key j∈neighbors K I then 1 else 0:=by
      apply Finset.sum_congr rfl;intro I _
      simp [neighborhoodSources,Finset.sum_boole]
    _=∑ j:Fin d,∑ I∈occupied key,if key j∈neighbors K I then 1 else 0:=Finset.sum_comm
    _≤∑ _j:Fin d,(2*K+1)^2:=by
      apply Finset.sum_le_sum;intro j _
      simpa [Finset.sum_boole] using cells j
    _=_:=by simp
end NLARootBatch.MomentGeometry
end
