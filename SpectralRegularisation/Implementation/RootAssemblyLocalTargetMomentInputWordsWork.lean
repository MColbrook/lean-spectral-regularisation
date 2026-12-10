module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetMeasuredFrameWork
public import SpectralRegularisation.Implementation.RootBatchEmbedTrueMomentSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
namespace NLARootBatch.LocalTarget
open NLARootBatch.Packed Matrix DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction
 NLARootBatch.MomentEmbed NLARootGeneralCandidate NLAResolventTrueVectors NLAResolventVectorAccuracy NLARootBatch.Gather
structure MomentInputWords {n r l:ℕ}(D:SourceData n r l)(z:Fin n→ℂ)(pick:Selected D z)(d τ M:ℕ)(a:MachineState):Prop where
  dimension:a.indices 180000=n
  maximum:max (a.indices 187430) (a.indices 187440)=M
  order:a.indices 190379=taylorDepth τ n
  stride:a.indices 187462=n-d
  bits:a.indices 187463=momentPackingBits n (momentPrecision τ n)
  mesh:a.registers 187464=groupMesh (momentPackingBits n (momentPrecision τ n))
  shift:a.registers 187465=(groupMantissa (momentPackingBits n (momentPrecision τ n)):ℝ)
  radix:a.registers 187466=((2^(26*momentPackingBits n (momentPrecision τ n)):ℕ):ℝ)
  nodeSpan:a.indices 113707+2*n≤a.indices 31
  pairSpan:a.indices 140017+2*n≤a.indices 31
  nodes:∀i:Fin n,memWord a.memory (a.indices 113707) i.val=z i
  pairs:∀i:Fin n,memWord a.memory (a.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i)
  radius:0<a.registers 106180
theorem MomentInputWords.move {n r l:ℕ}{D:SourceData n r l}{z:Fin n→ℂ}{pick:Selected D z}{d τ M:ℕ}
    {a f:MachineState}(h:MomentInputWords D z pick d τ M a)(fr:MeasurementFrame a f):MomentInputWords D z pick d τ M f:=by
  have np:=fr.source 113707 (by decide)
  have pp:=fr.source 140017 (by decide)
  refine ⟨(fr.source _ (by decide)).trans h.dimension,?_,(fr.saved _ (by decide)).trans h.order,
    (fr.source _ (by decide)).trans h.stride,(fr.source _ (by decide)).trans h.bits,
    (fr.realWord _ (by decide)).trans h.mesh,(fr.realWord _ (by decide)).trans h.shift,(fr.realWord _ (by decide)).trans h.radix,
    by rw [np];exact h.nodeSpan.trans fr.growth,by rw [pp];exact h.pairSpan.trans fr.growth,?_,?_,?_⟩
  · rw [fr.source _ (by decide : 187430∈measuredSourceKeys),fr.source _ (by decide :187440∈measuredSourceKeys)];exact h.maximum
  · intro i;rw [np];exact (NLARootBatch.MomentEmbed.read_before fr.memory (by have:=h.nodeSpan;have:=i.isLt;omega)).trans (h.nodes i)
  · intro i;rw [pp];exact (NLARootBatch.MomentEmbed.read_before fr.memory (by have:=h.pairSpan;have:=i.isLt;omega)).trans (h.pairs i)
  · rw [fr.realWord _ (by decide :106180∈[106180,187464,187465,187466])];exact h.radius
end NLARootBatch.LocalTarget
end
