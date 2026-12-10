module

public import SpectralRegularisation.Implementation.RootBatchReferencePublishedCoarseRowsWork
public import SpectralRegularisation.Implementation.RootBatchReferencePairScheduleAddressesWork
public import SpectralRegularisation.Implementation.RootBatchReferenceAllFineSupportLevelsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2000000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLANaturalIndexCode NLABalancedRecoveryStageSequence
structure TicketSpatialSource {k:ℕ}(x:Fin k→ℂ)(T base top:ℕ)(a:MachineState):Prop where
  size:a.indices 190490=k
  height:a.indices 190302=T
  stride:a.indices 190492=levelStorageWords k
  ptr:a.indices 190491=base
  depth:a.indices 190425=Nat.clog 2 (k+1)
  leaves:a.indices 190365=2^Nat.clog 2 (k+1)
  tableRoom:a.indices 190544+(k+1)≤top
  table:∀ i,i≤k → a.memory (a.indices 190544+i)=(i:ℝ)
  pathRoom:a.indices 190340+k*pathSize T≤top
  path:∀ i,PathWords x T (a.indices 190340) a.memory i
  room:∀ g,g≤T → base+g*levelStorageWords k+levelStorageWords k≤top
  levels:∀ g,g≤T → StoredSpatialLevel x g (base+g*levelStorageWords k) a.memory
def fetchPairSupport (side:Bool):=sequenceProgram (fetchCoarseRows side) (program routePairLevels)
theorem fetch_pair_support {n d p floor top h T base:ℕ} (side:Bool) (x:Fin (n-d)→ℂ) (i:Fin (n-d))
    {R:ℕ→ℕ→ℂ} (a:MachineState)(pc:a.pc=0) (sources:TicketSpatialSource x T base top a)
    (win:PublishedWindow p floor (recordOf side a) top x h i R a.memory)
    (lh:a.indices 190345=h)(rank:a.indices 190521=i.val)(radix:a.registers 190368=(2:ℝ)^h)(ht:h≤T)
    (beforeSlab:top≤a.indices 191520)(stride:a.indices 191522=(T+1)*(n-d)):
    let S:=pairScheduleBase (a.indices 191520) T (n-d) h i.val
    ∃ t f,execute (fetchPairSupport side) t a=some f ∧ Halted (fetchPairSupport side) f ∧
      t≤63+11*Nat.clog 2 (win.rowPtr+1)+11*Nat.clog 2 (win.rows.length+1) ∧
      PairLevelFamily x win.rows h T base f ∧ f.indices 190575=0 ∧ f.indices 191510=0 ∧ f.indices 191511=T+1-h ∧
      f.indices 31=S ∧ f.indices 192400=h ∧ f.indices 192401=i.val ∧ f.indices 192403=win.rows.length ∧ f.memory=a.memory ∧
      (∀ q,coarseLabelsKept q → q∉[31,191523,191528,191529,192400,192401,192403,191510,191511,190575] → f.indices q=a.indices q) ∧
      ∀ q,4≤q → f.registers q=a.registers q:=by
  intro S
  obtain ⟨t,b,fetch,hb,cost,rows,len,mem,bi,br⟩:=fetch_coarse_rows side x i R a pc win
  let b0:MachineState:={b with pc:=0}
  obtain ⟨router,hr,_⟩:=program_correct routePairLevels b0 rfl
  let f:=relocateState (fetchCoarseRows side).length (run routePairLevels b0)
  obtain ⟨ft,coarse,coarseRank,rowCount,depart,reset,row0,fi⟩:=route_pair_levels b0
  have ix(q:ℕ)(keep:coarseLabelsKept q)(other:q∉[31,191523,191528,191529,192400,192401,192403,191510,191511,190575]):
      f.indices q=a.indices q:=(fi q other).trans (bi q keep)
  have reals(q:ℕ)(lo:4≤q):f.registers q=a.registers q:=(congrFun (run_reals routePairLevels b0) q).trans (br q lo)
  have memory:f.memory=a.memory:=(run_memory routePairLevels b0).trans mem
  have sz:b0.indices 190490=n-d:=(bi _ (by decide)).trans sources.size
  have lev:b0.indices 190345=h:=(bi _ (by decide)).trans lh
  have pos:b0.indices 190521=i.val:=(bi _ (by decide)).trans rank
  have H:b0.indices 190302=T:=(bi _ (by decide)).trans sources.height
  have lim:b0.indices 191522=(T+1)*(n-d):=(bi _ (by decide)).trans stride
  have origin:b0.indices 191520=a.indices 191520:=bi _ (by decide)
  have frontier:f.indices 31=S:=by simpa only [f,relocateState,lev,pos,sz,lim,origin,S,pairScheduleBase] using ft
  have room:top≤f.indices 31:=by rw [frontier];exact beforeSlab.trans (Nat.le_add_right _ _)
  have ord:f.indices 190544=a.indices 190544:=ix _ (by decide) (by decide)
  have path:f.indices 190340=a.indices 190340:=ix _ (by decide) (by decide)
  have rowPtr:f.indices 190480=win.rowPtr:=(fi _ (by decide)).trans rows
  have rowLen:f.indices 190481=win.rows.length:=(fi _ (by decide)).trans len
  have ready:SpatialLevelReady x h base f:=⟨(ix _ (by decide) (by decide)).trans sources.size,
    (ix _ (by decide) (by decide)).trans lh,(ix _ (by decide) (by decide)).trans sources.stride,
    (ix _ (by decide) (by decide)).trans sources.ptr,(ix _ (by decide) (by decide)).trans sources.depth,
    (ix _ (by decide) (by decide)).trans sources.leaves,(reals _ (by decide)).trans radix,
    (sources.room h ht).trans room,memory.symm ▸ sources.levels h ht⟩
  have family:PairLevelFamily x win.rows h T base f:=
    ⟨⟨ready,(ix _ (by decide) (by decide)).trans sources.height,rowLen,by rw [rowPtr,memory];exact win.rowWords,
       by rw [rowPtr];exact win.packed.rowLive.trans room,
       ⟨by rw [ord];exact sources.tableRoom.trans room,by intro y hy;rw [memory,ord];exact sources.table y hy⟩,
       by rw [path];exact sources.pathRoom.trans room,by rw [path,memory];exact sources.path⟩,
     ht,fun g _ hg=>(sources.room g hg).trans room,fun g _ hg=>memory.symm ▸ sources.levels g hg⟩
  exact ⟨_,f,execute_sequence _ _ _ _ _ _ _ fetch hb router,halted_sequence _ _ _ hr,by change t+1+14≤_;omega,
    family,row0,reset,by simpa only [f,relocateState,H,lev] using depart,frontier,coarse.trans lev,coarseRank.trans pos,rowCount.trans len,memory,ix,reals⟩
end NLARootBatch.MomentGeometry
end
