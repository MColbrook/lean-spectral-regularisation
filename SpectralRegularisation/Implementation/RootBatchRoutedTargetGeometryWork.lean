module

public import SpectralRegularisation.Implementation.RootBatchRoutedTargetFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode
theorem routed_target_geometry {n r s:ℕ} (i:Fin n) (side:Bool) (a:MachineState) (pc:a.pc=0)
    (dim:a.indices 177003=n) (lbl:a.indices 184200=i.val) (wr:a.indices 177016=r) (wl:a.indices 177017=s)
    (B:ℕ) (rawR:a.indices 113711+2*(r*n)≤B) (rawL:a.indices 113712+2*(n*s)≤B)
    (guard:B+2*n≤a.indices (sourcePort side 177018)):
    let c:={run (routeTargetNormArgs side) a with pc:=0}
    let w:=if side then s else r
    c.indices 143000=w ∧ c.indices 132699=a.indices (normBasePort side)+2*i.val ∧
      cofactorGatherDest c side=panelRowAddress a side w ∧
      cofactorGatherOrigin c side+w*(2*cofactorGatherStride c side)≤panelRowAddress a side w ∧
      scaleWordAddress c side=scaleWordAddress a side:=by
  intro c w
  obtain ⟨_,_,width,ptr,panel,_,_,_⟩:=target_norm_route a pc side
  have frame:= (route_target_frame a pc side).2
  have widthC:c.indices 143000=w:=by
    change (run (routeTargetNormArgs side) a).indices 143000=_
    rw [width];cases side <;> first | exact wr | exact wl
  have labelC:c.indices 184200=i.val:=(frame _ (by decide)).trans lbl
  have dimC:c.indices 177003=n:=(frame _ (by decide)).trans dim
  have ordinal:c.indices 143010=a.indices 143010:=frame _ (by decide)
  have pn:c.indices (selectedPanel side)=a.indices (sourcePort side 177018):=panel
  refine ⟨widthC,ptr.trans (by rw [lbl]),?_,?_,?_⟩
  · unfold cofactorGatherDest panelRowAddress;rw [pn,ordinal,widthC]
  · have right:c.indices 113711=a.indices 113711:=frame _ (by decide)
    have left:c.indices 113712=a.indices 113712:=frame _ (by decide)
    have il:=i.isLt
    cases side
    · change c.indices 113711+2*c.indices 184200+r*(2*c.indices 177003)≤a.indices 177018+2*(a.indices 143010*r)
      rw [right,labelC,dimC]
      change B+2*n≤a.indices 177018 at guard
      rw [show r*(2*n)=2*(r*n) by ring];omega
    · change c.indices 113712+2*(c.indices 184200*c.indices 143000)+s*(2*1)≤a.indices 177019+2*(a.indices 143010*s)
      change c.indices 143000=s at widthC
      rw [left,labelC,widthC]
      change B+2*n≤a.indices 177019 at guard
      have m:=Nat.mul_le_mul_right s (Nat.succ_le_of_lt il);rw [Nat.succ_mul] at m;omega
  · unfold scaleWordAddress
    rw [ordinal,frame _ (by cases side <;> decide)]
end NLARootBatch.Packed
end
