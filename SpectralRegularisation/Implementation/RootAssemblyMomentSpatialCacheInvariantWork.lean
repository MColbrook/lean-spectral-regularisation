module

public import SpectralRegularisation.Implementation.RootAssemblyMomentPrepareSpatialRankWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentPublishedWindowWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramSpanTransportWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentCacheWindowFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialSweepRadixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.Packed
open scoped Matrix.Norms.L2Operator

def slotEnd (dir levels k:ℕ):ℕ:=dir+12*(levels*k)
theorem slot_fits {dir h levels k j:ℕ}(hl:h<levels)(jl:j<k):
    descriptorAddress dir k h j+12≤slotEnd dir levels k:=by
  have v:=Nat.mul_le_mul_right k hl;rw [Nat.succ_mul] at v;unfold slotEnd descriptorAddress;omega
theorem slot_starts {dir k h j:ℕ}:dir≤descriptorAddress dir k h j:=Nat.le_add_right _ _

structure SpatialCacheInput {n d:ℕ}(p floor start levels:ℕ)(side:Bool)(x:Fin (n-d)→ℂ)(R:ℕ→ℕ→ℂ)(a:MachineState):Prop where
  norm:∀i,‖x i‖≤2
  order:2≤n
  bank:IntegerGramBank n d p R (a.indices (mantissaPort side)) a
  before:a.indices (mantissaPort side)+2*((n-d)*(n-d))≤a.indices (gramDirectoryPort side)
  endBefore:slotEnd (a.indices (gramDirectoryPort side)) levels (n-d)≤floor
  floorLive:floor≤a.indices 31
  width:a.indices 187462=n-d
  bits:a.indices 187463=momentPackingBits n p
  shift:a.registers 187465=(groupMantissa (momentPackingBits n p):ℝ)
  radix:a.registers 187466=((2^(26*momentPackingBits n p):ℕ):ℝ)
  size:a.indices 190490=n-d
  stride:a.indices 190492=levelStorageWords (n-d)
  origin:a.indices 190491=start
  depth:a.indices 190425=Nat.clog 2 ((n-d)+1)
  leaves:a.indices 190365=2^Nat.clog 2 ((n-d)+1)
  afterArena:floor≤start
  levelLive:∀h,h<levels → start+h*levelStorageWords (n-d)+levelStorageWords (n-d)≤a.indices 31
  stored:∀h,h<levels → StoredSpatialLevel x h (start+h*levelStorageWords (n-d)) a.memory

structure SpatialCachePrefix {n d:ℕ}(p floor levels:ℕ)(side:Bool)(x:Fin (n-d)→ℂ)(R:ℕ→ℕ→ℂ)
    (a:MachineState)(h j:ℕ)(s:MachineState):Prop where
  level:s.indices 190345=h
  row:s.indices 190521=j
  dimension:s.indices 190522=n-d
  total:s.indices 190524=levels
  power:s.registers 190368=(2:ℝ)^h
  idx:∀ i∈sweepInts,i≠190345 → s.indices i=a.indices i
  reg:∀ i∈sweepReals,i≠190368 → s.registers i=a.registers i
  grown:a.indices 31≤s.indices 31
  preExisting:∀z,z<a.indices 31 → z<a.indices (gramDirectoryPort side) ∨ slotEnd (a.indices (gramDirectoryPort side)) levels (n-d)≤z → s.memory z=a.memory z
  known:∀g (r:Fin (n-d)),g<h ∨ g=h ∧ r.val<j → FirstCellRank x g r →
    Nonempty (PublishedWindow p floor (descriptorAddress (a.indices (gramDirectoryPort side)) (n-d) g r.val)
      (s.indices 31) x g r R s.memory)

theorem SpatialCachePrefix.pc {n d p floor levels h j:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a s:MachineState}
    (v:SpatialCachePrefix p floor levels side x R a h j s)(pc:ℕ):SpatialCachePrefix p floor levels side x R a h j {s with pc:=pc}:=⟨v.level,v.row,v.dimension,v.total,v.power,v.idx,v.reg,v.grown,v.preExisting,v.known⟩

theorem SpatialCacheInput.current_level {n d p floor start levels h j:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a s:MachineState}
    (ini:SpatialCacheInput p floor start levels side x R a)(now:SpatialCachePrefix p floor levels side x R a h j s)(hl:h<levels):
    SpatialLevelReady x h start s:=by
  let dir:=a.indices (gramDirectoryPort side)
  have table:=ini.stored h hl
  have cover:=ini.levelLive h hl
  refine ⟨(now.idx _ (by decide) (by decide)).trans ini.size,now.level,(now.idx _ (by decide) (by decide)).trans ini.stride,
    (now.idx _ (by decide) (by decide)).trans ini.origin,(now.idx _ (by decide) (by decide)).trans ini.depth,
    (now.idx _ (by decide) (by decide)).trans ini.leaves,now.power,cover.trans now.grown,?_⟩
  apply table.transport
  intro i low high
  exact now.preExisting _ (high.trans_le cover) (Or.inr (ini.endBefore.trans (ini.afterArena.trans ((Nat.le_add_right _ _).trans low))))

theorem SpatialCacheInput.current_bank {n d p floor start levels h j:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a s:MachineState}
    (ini:SpatialCacheInput p floor start levels side x R a)(now:SpatialCachePrefix p floor levels side x R a h j s):
    IntegerGramBank n d p R (s.indices (mantissaPort side)) s:=by
  have ptr:s.indices (mantissaPort side)=a.indices (mantissaPort side):=by cases side <;>exact now.idx _ (by decide) (by decide)
  rw [ptr];apply ini.bank.on_span (ini.bank.span.trans now.grown)
  intro i _ hi;exact now.preExisting _ (hi.trans_le ini.bank.span) (Or.inl (hi.trans_le ini.before))

end NLARootBatch.MomentConstruction
end
