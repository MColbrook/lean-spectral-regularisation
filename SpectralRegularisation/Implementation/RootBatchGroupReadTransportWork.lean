module

public import SpectralRegularisation.Implementation.RootBatchGroupReadBoundsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANodewiseQuotient

theorem GroupWordFrame.pending {a f : MachineState} {G : SelectedGroup} {N B : ℕ} {left : Bool}
    (h : GroupWordFrame a f B) (cap : GroupReadBounds G a left B) (p : PendingThin a N G.levelBits G.size G.rank G.columns) :
    PendingThin f N G.levelBits G.size G.rank G.columns :=by
  have cp (z : Bool) : f.indices (columnPort z)=a.indices (columnPort z):=by
    cases z <;> first | exact h.directory (3,132707) (by decide +kernel) | exact h.directory (4,132708) (by decide +kernel)
  have bp (z : Bool) : f.indices (biasPort z)=a.indices (biasPort z):=by
    cases z <;> first | exact h.directory (5,132709) (by decide +kernel) | exact h.directory (6,132710) (by decide +kernel)
  refine ⟨⟨(h.directory (0,132700) (by decide +kernel)).trans p.parameters.count,(h.directory (1,132701) (by decide +kernel)).trans p.parameters.height,
    (h.directory (2,132702) (by decide +kernel)).trans p.parameters.bits,(h.reals (15,132730) (by decide +kernel)).trans p.parameters.mesh,
    (h.reals (16,132731) (by decide +kernel)).trans p.parameters.limit,(h.reals (17,132732) (by decide +kernel)).trans p.parameters.radix,
    (h.reals (18,132733) (by decide +kernel)).trans p.parameters.place,p.parameters.positive,p.parameters.small,p.parameters.budget⟩,p.entries,?_,?_,?_⟩
  · intro z;rw [cp,h.front];exact p.cs z
  · intro z;rw [bp,h.front];exact p.bs z
  · intro z;rw [cp,bp];exact (p.resident z).transport _ (cap.uCols z) (cap.uBias z) h.words

theorem GroupWordFrame.triangle {a f : MachineState} {G : SelectedGroup} {N B : ℕ} {left : Bool}
    (h : GroupWordFrame a f B) (cap : GroupReadBounds G a left B) (p : ResidentR a N G.levelBits G.height G.size G.triangle) :
    ResidentR f N G.levelBits G.height G.size G.triangle :=by
  have cp (z : Bool) : f.indices (nextColumn z)=a.indices (nextColumn z):=by
    cases z <;> first | exact h.directory (11,132811) (by decide +kernel) | exact h.directory (12,132812) (by decide +kernel)
  have bp (z : Bool) : f.indices (nextBias z)=a.indices (nextBias z):=by
    cases z <;> first | exact h.directory (13,132813) (by decide +kernel) | exact h.directory (14,132814) (by decide +kernel)
  refine ⟨(h.directory (1,132701) (by decide +kernel)).trans p.count,(h.directory (10,132810) (by decide +kernel)).trans p.height,
    (h.directory (2,132702) (by decide +kernel)).trans p.bits,(h.reals (15,132730) (by decide +kernel)).trans p.mesh,
    (h.reals (16,132731) (by decide +kernel)).trans p.limit,(h.reals (17,132732) (by decide +kernel)).trans p.radix,
    (h.reals (20,132817) (by decide +kernel)).trans p.place,p.positive,p.small,p.budget,p.bounds,?_,?_,?_⟩
  · intro z;rw [cp,h.front];exact p.cs z
  · intro z;rw [bp,h.front];exact p.bs z
  · intro z;rw [cp,bp];exact (p.data z).transport _ (cap.rCols z) (cap.rBias z) h.words

theorem GroupWordFrame.source {a f : MachineState} {G : SelectedGroup} {B : ℕ} {left : Bool}
    (h : GroupWordFrame a f B) (cap : GroupReadBounds G a left B) (small : G.rank≤a.indices 143000)
    (p : SourceGroupRows a G.size G.rank G.columns G.target G.poles) :
    SourceGroupRows f G.size G.rank G.columns G.target G.poles :=by
  have pp : f.indices 132751=a.indices 132751:=h.directory (7,132751) (by decide +kernel)
  have raw : f.indices 132754=a.indices 132754:=h.directory (8,132754) (by decide +kernel)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [h.target,h.node _ cap.target];exact p.node
  · rw [h.target,h.front];exact p.nodeSpan
  · intro j hj;rw [pp,h.node _ (cap.poles j hj)];exact p.polesRead j hj
  · intro j hj;rw [pp,h.front];exact p.polesSpan j hj
  · rw [h.width,raw,h.front];exact p.matrixSpan
  · intro i hi j hj;rw [h.width] at hj;rw [h.width,raw]
    have keep:=NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ h.words (cap.raw i hi j hj)
    rw [keep,p.factors i hi j hj]
    apply Finset.sum_congr rfl;intro k hk;rw [h.factor cap k j ((Finset.mem_range.mp hk).trans_le small) hj]

theorem GroupWordFrame.inputs {a f : MachineState} {G : SelectedGroup} {N B : ℕ} {left : Bool}
    (h : GroupWordFrame a f B) (cap : GroupReadBounds G a left B) (p : G.Inputs a N left) : G.Inputs f N left :=by
  have fac : f.indices 132780=a.indices 132780:=h.directory (9,132780) (by decide +kernel)
  refine ⟨h.pending cap p.pending,h.triangle cap p.triangular,h.source cap p.small p.source,?_,?_,?_,
    (h.reals (19,132734) (by decide +kernel)).trans p.scale,p.nz,p.spacing,?_,?_,?_⟩
  · rw [h.width];exact p.small
  · rw [fac,h.width,h.front];exact p.hSpan
  · rw [h.compact,h.width,h.front];exact p.vSpan
  · rw [h.sum,h.front];exact p.sumSpan
  · intro k hk;rw [h.transform cap k (hk.trans_le p.small)];exact p.coeff k hk
  · intro j hj;rw [h.original cap j hj];exact p.coordinate j hj
end NLARootBatch.Packed
end
