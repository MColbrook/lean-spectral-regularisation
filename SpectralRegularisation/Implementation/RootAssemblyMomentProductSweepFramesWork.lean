module

public import SpectralRegularisation.Implementation.RootAssemblyMomentProductSweepDataWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialPrefixLevelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.MomentGeometry
variable {n d p floor start levels feat q base h j:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a s:MachineState}
variable {book:StaticFeatureCache p floor start levels feat q side x R a}

structure ProductCacheControls (n d p start:ℕ)(a:MachineState):Prop where
  dim:a.indices 190490=n-d
  stride:a.indices 190492=levelStorageWords (n-d)
  startAddr:a.indices 190491=start
  depth:a.indices 190425=Nat.clog 2 ((n-d)+1)
  leaves:a.indices 190365=2^Nat.clog 2 ((n-d)+1)
  bits:a.indices 187463=momentPackingBits n p
  mesh:a.registers 187464=groupMesh (momentPackingBits n p)
  shift:a.registers 187465=(groupMantissa (momentPackingBits n p):ℝ)
  radix:a.registers 187466=((2^(26*momentPackingBits n p):ℕ):ℝ)

theorem ProductSweepPrefix.pc (w:ProductSweepPrefix book base h j s)(pc:ℕ):ProductSweepPrefix book base h j {s with pc:=pc}:=by
  refine ⟨w.lev,w.rank,w.size,w.total,w.levelPower,w.keep,w.keepR,w.grown,w.next,w.old,?_⟩
  intro g gh r first earlier;have v:=w.done g gh r first earlier;exact ⟨v.values,v.live⟩

theorem product_prefix_initial (book:StaticFeatureCache p floor start levels feat q side x R a)
    (h:a.indices 190345=0)(j:a.indices 190521=0)(k:a.indices 190522=n-d)(total:a.indices 190524=levels)
    (unit:a.registers 190368=1)(front:a.indices 31≤base):ProductSweepPrefix book base 0 0 a:=by
  refine ⟨h,j,k,total,by simpa using unit,fun _ _ _=>rfl,fun _ _ _=>rfl,le_rfl,?_,fun _ _=>rfl,?_⟩
  · simpa [productRankStart,productSlotAddress,productSlotIndex] using front
  · intro g _ r _ prev;omega

theorem ProductSweepPrefix.current_level (w:ProductSweepPrefix book base h j s)(before:ProductCacheControls n d p start a)(hl:h<levels):
    SpatialLevelReady x h start s:=by
  have cover:=book.knownLevel h hl
  refine ⟨(w.keep _ (by decide) (by decide)).trans before.dim,w.lev,(w.keep _ (by decide) (by decide)).trans before.stride,
    (w.keep _ (by decide) (by decide)).trans before.startAddr,(w.keep _ (by decide) (by decide)).trans before.depth,
    (w.keep _ (by decide) (by decide)).trans before.leaves,w.levelPower,cover.trans w.grown,?_⟩
  exact (book.storedLevel h hl).transport (fun z _ hi=>w.old z (hi.trans_le cover))

theorem product_prefix_next_level (w:ProductSweepPrefix book base h (n-d) s):ProductSweepPrefix book base (h+1) 0 (spatialNextState s):=by
  obtain ⟨_,_,zero,lev,pow,mem,ix,reg⟩:=advance_spatial_level s
  have top:(spatialNextState s).indices 31=s.indices 31:=ix _ (by decide)
  refine ⟨lev.trans (congrArg (·+1) w.lev),zero,(ix _ (by decide)).trans w.size,
    (ix _ (by decide)).trans w.total,?_,?_,?_,top.symm ▸ w.grown,?_,?_,?_⟩
  · rw [pow,w.levelPower,pow_succ,mul_comm]
  · intro i hi void
    have safe:∀i∈productControlPorts,i∉[190345,190521,191110,191111,191112] → i∉[190521,190529,190345]:=by decide +kernel
    exact (ix i (safe i hi void)).trans (w.keep i hi void)
  · intro i hi safe;exact (reg i safe).trans (w.keepR i hi safe)
  · rw [top,←product_level_next];exact w.next
  · intro z lo;exact (congrFun mem z).trans (w.old _ lo)
  · intro g gh r first earlier
    have prev:g<h ∨ g=h ∧ r.val<n-d:=by
      rcases earlier with lt|⟨_,bad⟩
      · by_cases eq:g=h
        · exact Or.inr ⟨eq,r.isLt⟩
        · exact Or.inl (by omega)
      · omega
    exact (w.done g gh r first prev).copy top.ge (fun i _=>congrFun mem i)
end NLARootBatch.MomentConstruction
end
