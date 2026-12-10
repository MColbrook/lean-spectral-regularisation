module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetGramFromSelectionWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetQueryHeaderWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetPreparedSearchWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLANaturalIndexCode
structure SelectedLayout (side:Bool)(k r T M s dst out raw atlas:ℕ)(a:MachineState):Prop where
  actualK:a.indices 193173=k
  precision:a.indices 193174=r*s
  padded:a.indices 193175=M*s
  groups:a.indices 193225=(T+1)*1681
  records:a.indices 191400=raw
  depth:a.indices 190302=T
  atlasSize:a.indices (if side then 192135 else 192132)=(T+1)*k*(r*s)
  dstGram:a.indices 193140=out
  width:a.indices 193141=(T+1)*1681*(M*s)+1
  atlasBase:a.indices (atlasBasePort side)=atlas
  atlasDim:a.indices (atlasStridePort side)=(T+1)*k*(r*s)+k+1
  row:a.indices 193240=0
  col:a.indices 193241=0
  lim:a.indices 193242=(T+1)*1681+1
  term:a.indices 190379=s
  maximum:a.indices 191410=M
  coefficient:a.indices 193229=dst
  savedRaw:a.indices 193170=raw
  singleton:a.indices 193185=levelOutput dst M s (T+1)
theorem selected_layout_from_header {k r T M s atlas:ℕ}(side:Bool)(a f:MachineState)
    (kept:∀ j,searchTailI j → f.indices j=(run (queryHeaderArgs side) a).indices j)
    (dk:a.indices 190490=k)(dr:a.indices (if side then 187440 else 187430)=r)(dt:a.indices 190302=T)
    (exp:a.indices 190379=s)(mx:a.indices 191410=M)(w:a.indices 187500=(T+1)*1681*(M*s)+1)
    (ap:a.indices (atlasBasePort side)=atlas)(st:a.indices (atlasStridePort side)=(T+1)*k*(r*s)+k+1)
    (size:a.indices (if side then 192135 else 192132)=(T+1)*k*(r*s)):
    let m:=a.indices 187500
    let i:=a.indices 190453
    let dst:=a.indices (targetCoefficientsPort side)+2*(i*m)
    let out:=a.indices (targetGramPort side)+2*(i*m*m)
    SelectedLayout side k r T M s dst out (a.indices 31) atlas f:=by
  intro m i dst out
  obtain ⟨hc,hg,hw,hn,hk,hq,hcap,hgnum,hlim,row,col,_,hraw,hr,free⟩:=query_header_args side a
  have orig(j:ℕ)(kf:searchTailI j)(outside:j∉queryHeaderDst):f.indices j=a.indices j:=(kept j kf).trans (free j outside)
  refine ⟨(kept _ (by decide)).trans (hk.trans dk),?_,?_,?_,(kept _ (by decide)).trans hr,(orig _ (by decide) (by decide)).trans dt,
    (orig _ (by cases side <;>decide) (by cases side <;>decide)).trans size,(kept _ (by decide)).trans hg,(kept _ (by decide)).trans (hw.trans w),
    (orig _ (by cases side <;>decide) (by cases side <;>decide)).trans ap,
    (orig _ (by cases side <;>decide) (by cases side <;>decide)).trans st,(kept _ (by decide)).trans row,(kept _ (by decide)).trans col,?_,
    (orig _ (by decide) (by decide)).trans exp,(orig _ (by decide) (by decide)).trans mx,(kept _ (by decide)).trans hc,(kept _ (by decide)).trans hraw,?_⟩
  · rw [kept 193174 (by decide),hq,dr,exp]
  · rw [kept 193175 (by decide),hcap,mx,exp]
  · rw [kept 193225 (by decide),hgnum,dt]
  · rw [kept 193242 (by decide),hlim,dt]
  · rw [kept 193185 (by decide),hn]
    change dst+2*(a.indices 187500-1)=levelOutput dst M s (T+1)
    rw [w];simp only [Nat.add_sub_cancel];unfold levelOutput;ring
end NLARootBatch.LocalTarget
end
