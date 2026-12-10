module

public import SpectralRegularisation.Implementation.RootAssemblyMomentStaticCacheFromPolesWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentPrepareCacheFromPolesWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentFillPricedSpatialLevelsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.MomentConstruction
open NLARootBatch.MomentGeometry DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Packed
/- Retains the same traced frontier monotonicity as the checked fill of the spatial levels. -/
theorem build_static_cache_grows {n d p floor T:ℕ}(side:Bool)(x:Fin (n-d)→ℂ)(R:ℕ→ℕ→ℂ)(a:MachineState)(pc:a.pc=0)
    (dim:a.indices 180000=n)(cut:a.indices 185150=d)(depth:a.indices 190302=T)(span:a.indices 181231+2*(n-d)≤a.indices 31)
    (poles:∀i:Fin (n-d),NLAPolynomialDegree.readComplex a.memory (a.indices 181231) i.val=x i)(norm:∀i,‖x i‖≤2)
    (order:2≤n)(bank:IntegerGramBank n d p R (a.indices (mantissaPort side)) a)
    (before:a.indices (mantissaPort side)+2*((n-d)*(n-d))≤a.indices (gramDirectoryPort side))
    (finish:slotEnd (a.indices (gramDirectoryPort side)) (T+1) (n-d)≤floor)(floorLive:floor≤a.indices 31)
    (width:a.indices 187462=n-d)(bits:a.indices 187463=momentPackingBits n p)
    (H:a.registers 187465=(groupMantissa (momentPackingBits n p):ℝ))(P:a.registers 187466=((2^(26*momentPackingBits n p):ℕ):ℝ))
    (scanWidth:a.indices 190522=n-d):
    let B:=a.indices 31+(n-d)*pathSize T
    let dir:=a.indices (gramDirectoryPort side)
    ∃t f,execute (buildStaticCacheFromPoles side) t a=some f ∧ Halted (buildStaticCacheFromPoles side) f ∧
      t≤pathLevelClock (n-d) T+4*Nat.clog 2 ((n-d)+1)+27+(T+1)*(spatialLevelTime (n-d) (momentPackingBits n p)+9) ∧
      f.indices 31≤B+(T+1)*levelStorageWords (n-d)+(T+1)*(3*((n-d)*(n-d))+19686*(n-d)) ∧
      (∀h,h≤T → ∀j:Fin (n-d),FirstCellRank x h j → Nonempty (PublishedWindow p floor (descriptorAddress dir (n-d) h j.val) (f.indices 31) x h j R f.memory)) ∧
      (∀h,h≤T → StoredSpatialLevel x h (B+h*levelStorageWords (n-d)) f.memory) ∧
      (∀z,z<a.indices 31 → z<dir ∨ slotEnd dir (T+1) (n-d)≤z → f.memory z=a.memory z) ∧ a.indices 31≤f.indices 31:=by
  intro B dir
  obtain ⟨u,g,prep,hg,cu,physical,zero,j0,size,levels,one,front,old,ix,_⟩:=prepare_cache_from_pole_words side x R a pc dim cut depth span poles norm order bank before finish floorLive width bits H P scanWidth
  obtain ⟨v,f,scan,hf,cv,cap,known⟩:=fill_priced_spatial_levels side x R g physical zero j0 size levels one
  let out:=relocateState prepareSpatialCache.length f
  have base:g.indices (gramDirectoryPort side)=dir:=by cases side <;>exact ix _ (by decide)
  have begin:a.indices 31≤B:=Nat.le_add_right _ _
  have previous:a.indices 31≤g.indices 31:=begin.trans ((Nat.le_add_right _ _).trans_eq front.symm)
  refine ⟨_,out,execute_sequence _ _ _ _ _ _ _ prep hg scan,halted_sequence _ _ _ hf,?_,?_,?_,?_,?_,previous.trans known.grown⟩
  · change u+1+v≤_;omega
  · change f.indices 31≤_;rw [front] at cap;exact cap
  · intro h hl j first;rw [←base];exact known.known h j (Or.inl (by omega)) first
  · intro h hl
    apply (physical.stored h (by omega)).transport
    intro z low high
    have room:=physical.levelLive h (by omega)
    have beforeData:=physical.endBefore.trans physical.afterArena
    exact known.preExisting _ (high.trans_le room) (Or.inr (beforeData.trans ((Nat.le_add_right _ _).trans low)))
  · intro z lo outside
    exact (known.preExisting z (lo.trans_le previous) (base.symm ▸ outside)).trans (old z lo)
end NLARootBatch.MomentConstruction
end
