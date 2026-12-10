module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetLevelRecordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry
def geometryPorts : List ℕ := [190490,190492,190491,190425,190365,190302,190340,193210,190544]
structure TargetScanGeometry {k:ℕ}(x:Fin k→ℂ)(z:ℂ)(T start frozen:ℕ)(a:MachineState):Prop where
  present:frozen≤a.indices 31
  dimension:a.indices 190490=k
  maxDepth:a.indices 190302=T
  stride:a.indices 190492=levelStorageWords k
  startAddr:a.indices 190491=start
  depth:a.indices 190425=Nat.clog 2 (k+1)
  leaves:a.indices 190365=2^Nat.clog 2 (k+1)
  levelRoom:∀ h,h≤T → start+h*levelStorageWords k+levelStorageWords k≤frozen
  stored:∀ h,h≤T → StoredSpatialLevel x h (start+h*levelStorageWords k) a.memory
  pathRoom:a.indices 190340+k*pathSize T≤frozen
  paths:∀ i,PathWords x T (a.indices 190340) a.memory i
  queryRoom:a.indices 193210+2*(T+1)≤frozen
  query:∀ h,h≤T → a.memory (a.indices 193210+h)=((sourceKey (cellWidth h) z).1:ℝ) ∧
    a.memory (a.indices 193210+(T+1)+h)=((sourceKey (cellWidth h) z).2:ℝ)
  ordRoom:a.indices 190544+(k+1)≤frozen
  ordinals:∀ i,i≤k → a.memory (a.indices 190544+i)=(i:ℝ)
  point:pointAt a=z
theorem TargetScanGeometry.levelScene {k T start frozen:ℕ}{x:Fin k→ℂ}{z:ℂ}{a:MachineState}
    (old:TargetScanGeometry x z T start frozen a)(h:ℕ)(fit:h≤T)
    (level:a.indices 190345=h)(radix:a.registers 190368=(2:ℝ)^h):TargetLevel x z T h start a:=
  ⟨old.dimension,level,old.maxDepth,old.stride,old.startAddr,old.depth,old.leaves,radix,(old.levelRoom h fit).trans old.present,
    old.stored h fit,(old.query h fit).1,(old.query h fit).2,old.point⟩
theorem TargetScanGeometry.transport {k T start frozen:ℕ}{x:Fin k→ℂ}{z:ℂ}{a f:MachineState}
    (old:TargetScanGeometry x z T start frozen a)(top:frozen≤f.indices 31)
    (mem:∀ j,j<frozen → f.memory j=a.memory j)(ix:∀ j,j∈geometryPorts → f.indices j=a.indices j)
    (pt:pointAt f=pointAt a):TargetScanGeometry x z T start frozen f:=by
  have labels:=ix 190544 (by decide)
  have path:=ix 190340 (by decide)
  have query:=ix 193210 (by decide)
  refine ⟨top,(ix _ (by decide)).trans old.dimension,(ix _ (by decide)).trans old.maxDepth,
    (ix _ (by decide)).trans old.stride,(ix _ (by decide)).trans old.startAddr,(ix _ (by decide)).trans old.depth,
    (ix _ (by decide)).trans old.leaves,old.levelRoom,?_,?_,?_,?_,?_,?_,?_,pt.trans old.point⟩
  · intro h bound;exact (old.stored h bound).transport (fun y _ hi=>mem y (hi.trans_le (old.levelRoom h bound)))
  · rw [path];exact old.pathRoom
  · rw [path];exact path_from_prefix x T _ frozen _ _ old.pathRoom mem old.paths
  · rw [query];exact old.queryRoom
  · intro h bound;rw [query];have room:=old.queryRoom
    exact ⟨(mem _ (by omega)).trans (old.query h bound).1,(mem _ (by omega)).trans (old.query h bound).2⟩
  · rw [labels];exact old.ordRoom
  · intro j bound;rw [labels,mem _ (by have room:=old.ordRoom;omega)];exact old.ordinals j bound
end NLARootBatch.LocalTarget
end
