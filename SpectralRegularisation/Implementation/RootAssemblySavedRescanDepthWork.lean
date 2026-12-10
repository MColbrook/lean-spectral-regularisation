module

public import SpectralRegularisation.Implementation.RootIndividualRoundSelectorDepthWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceStarter
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector

theorem equal_observed_depth {p:Parameters} {A base:CMatrix p.n} {j:ℕ} {s r f a ready raw:MachineState}
    (h:RoundObservation p A base j s r f) (after:RoundObservation p A base j a ready raw)
    (x:physicalX p.n a=physicalX p.n s) (w:physicalW p.n a=physicalW p.n s)
    (v:physicalValues p.n a=physicalValues p.n s):depth ready=depth r:=by
  have ratios(i:ℕ)(hi:i<p.n):ratioSq ready i=ratioSq r i:=by
    let k:Fin p.n:=⟨i,hi⟩
    have eq:score ready i=score r i:=by
      change score ready k=score r k
      rw [after.scores k,h.scores k,x,w,v]
    unfold ratioSq;rw [after.radius,h.radius,after.scan_dimension,h.scan_dimension,eq]
  have fold (xs:List ℕ)(acc:ℝ)(good:∀ i∈xs,i<p.n):
      xs.foldl (fun b i=>max b (ratioSq ready i)) acc=xs.foldl (fun b i=>max b (ratioSq r i)) acc:=by
    induction xs generalizing acc with
    | nil => rfl
    | cons i tail ih =>
      simp only [List.foldl_cons]
      rw [ratios i (good i (by simp))]
      apply ih
      intro k hk;exact good k (by simp [hk])
  unfold depth maxRatio
  rw [after.scan_dimension,h.scan_dimension,fold (List.range p.n) 1 (fun _ hi=>List.mem_range.mp hi)]
end NLARootBatch.ReferenceStarter
end
