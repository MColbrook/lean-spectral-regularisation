module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetMeasuredFrameWork
public import SpectralRegularisation.Implementation.RootBatchEmbedTrueMomentSourceWork
public import SpectralRegularisation.Implementation.RootBatchPaidRegisterListWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Gather
 NLAResolventVectorAccuracy NLARootBatch.MomentEmbed NLARootBatch.LaneGuard NLALocalIterationMixedMomentExecutionData
open scoped Matrix.Norms.L2Operator
theorem guard_real_moment_source {n r l m t:ℕ}{D:SourceData n r l}{z:Fin n→ℂ}{pick:Selected D z}
    {a f:MachineState}{body:Program}(keys:List ℕ)(small:∀i∈keys,i<220000)
    (fresh:∀i∈[0,1,15,16,31,140015,140016],i∉keys)(fixed:∀i∈[113707,140017,106180],i∈keys)
    (op:execute body t {a with pc:=0}=some f)(stop:Halted body f)(src:RealMomentSource D z pick m f)
    (grow:a.indices 31≤f.indices 31)(mem:∀u,u<a.indices 31 → f.memory u=a.memory u)
    (nodes:a.indices 113707+2*n≤a.indices 31)(pairs:a.indices 140017+2*n≤a.indices 31)
    (zn:∀i:Fin n,memWord a.memory (a.indices 113707) i.val=z i)
    (pi:∀i:Fin n,memWord a.memory (a.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i))
    (radius:0<a.registers 106180):
    ∃b,execute (protect body keys) (t+7*keys.length) {a with pc:=0}=some b ∧ Halted (protect body keys) b ∧
      RealMomentSource D z pick m b ∧ b.indices 31=f.indices 31 ∧ b.memory=f.memory ∧
      ∀i∈keys,b.indices i=a.indices i ∧ b.registers i=a.registers i:=by
  obtain ⟨b,run,hb,ram,ix,re⟩:=protect_many op stop keys small
  have preserve(i:ℕ)(h:i∈[0,1,15,16,31,140015,140016]):b.indices i=f.indices i:=by
    have low:∀u∈[0,1,15,16,31,140015,140016],u<220000:=by decide +kernel
    simpa [fresh i h] using ix i (low i h)
  have old(i:ℕ)(h:i∈keys):b.indices i=a.indices i ∧ b.registers i=a.registers i:=
    ⟨by simpa [h] using ix i (small i h),by simpa [h] using re i (small i h)⟩
  have top:=preserve 31 (by decide)
  have np: b.indices 113707=a.indices 113707:=(old _ (fixed _ (by decide))).1
  have pp: b.indices 140017=a.indices 140017:=(old _ (fixed _ (by decide))).1
  have orig (i:ℕ)(h:i<a.indices 31):b.memory i=a.memory i:=(congrFun ram i).trans (mem i h)
  have val(side:Bool)(i:ℕ):targetRawNorm b m side i=targetRawNorm f m side i:=by
    cases side <;> unfold targetRawNorm <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> rw [preserve _ (by decide),preserve _ (by decide),ram]
  refine ⟨b,run,hb,?_,top,ram,old⟩
  refine ⟨(preserve _ (by decide)).trans src.dim,?_,(preserve _ (by decide)).trans src.features,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [(old _ (fixed 106180 (by decide))).2];exact radius
  · rw [preserve 15 (by decide),top];exact src.rc
  · rw [preserve 16 (by decide),top];exact src.rg
  · rw [preserve 140015 (by decide),top];exact src.lc
  · rw [preserve 140016 (by decide),top];exact src.lg
  · rw [np,top];exact nodes.trans grow
  · rw [pp,top];exact pairs.trans grow
  · intro i;rw [np];exact (NLARootBatch.MomentEmbed.read_before orig (by have:=i.isLt;omega)).trans (zn i)
  · intro i;rw [pp];exact (NLARootBatch.MomentEmbed.read_before orig (by have:=i.isLt;omega)).trans (pi i)
  · intro i;rw [val];exact src.right i
  · intro i;rw [val];exact src.left i
end NLARootBatch.LocalTarget
end
