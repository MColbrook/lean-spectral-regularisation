module

public import SpectralRegularisation.Implementation.RootBatchPencilFromLogWork
public import SpectralRegularisation.Implementation.RootBatchPenaltyCachedComplexWork

@[expose] public section

/-! Move the proxy work pointer past the completed pencil inputs. A
previously installed pair of tables below the live data remains resident. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Log
  NLAFFTClientReferenceCauchyPencilCharpolyValues NLARootBatch.Proxy

def scratchArgs : List Assignment := [.literal 131210 0,.add 131150 50108 131210]
def readyFactors := sequenceProgram buildFactors (program scratchArgs)

structure MemoryFrame (a f : MachineState) : Prop where
  mem : ∀ i,i<a.indices 31 → f.memory i=a.memory i
  ix : ∀ i : ℕ, 128000 ≤ i → i<131200 → i≠131150 → f.indices i=a.indices i
  reg : ∀ i : ℕ, 32 ≤ i → f.registers i=a.registers i
  scratch : a.indices 31≤f.indices 131150

theorem MemoryFrame.cache {n bits : ℕ} {H : ℤ} {M : Bool→ℕ→ℕ→ℤ} {s f : MachineState} (fr : MemoryFrame s f)
    (cache : PairCache n bits H M s) (old : s.indices 131150≤s.indices 31) : PairCache n bits H M f := by
  have upto : s.indices 131150≤f.indices 131150:=old.trans fr.scratch
  have ci (side : Bool) : f.indices (colSlot side)=s.indices (colSlot side):=by
    cases side <;> apply fr.ix <;> decide
  have bi (side : Bool) : f.indices (biasSlot side)=s.indices (biasSlot side):=by
    cases side <;> apply fr.ix <;> decide
  refine ⟨(fr.ix _ (by decide) (by decide) (by decide)).trans cache.dim,
    (fr.ix _ (by decide) (by decide) (by decide)).trans cache.kb,
    (fr.reg _ (by decide)).trans cache.bias,(fr.reg _ (by decide)).trans cache.radix,(fr.reg _ (by decide)).trans cache.width,
    ?_,?_,?_,?_,?_⟩
  · intro side;rw [ci,bi]
    exact (cache.tables side).transport _ (cache.cols side) (cache.biases side) (fun j hj=>fr.mem j (hj.trans_le old))
  · intro side;rw [ci];exact (cache.cols side).trans upto
  · intro side;rw [bi];exact (cache.biases side).trans upto
  · rw [fr.ix 131166 (by decide) (by decide) (by decide)];exact cache.rawLive.trans upto
  · rw [fr.ix 131167 (by decide) (by decide) (by decide)];exact cache.nomLive.trans_le upto

theorem scratch_slots (s : MachineState) : let f:=run scratchArgs s
    f.indices 131150=s.indices 50108 ∧ (∀ i : ℕ, i≠131150 → i≠131210 → f.indices i=s.indices i) := by
  intro f;constructor
  · simp [f,scratchArgs,run,applyAssignment,destination,value,Function.update]
  · intro i h1 h2;apply run_index_outside;intro w hw
    have ne : i∉scratchArgs.map destination:=by simp [scratchArgs,destination];omega
    exact fun eq=>ne (List.mem_map.mpr ⟨w,hw,eq.symm⟩)

theorem ready_from_log {N k B : ℕ} (s : MachineState) (pc : s.pc=0)
    (dim : s.indices 130800=N) (cnt : s.indices 130802=k) (bank : s.indices 131202=B)
    (live : recordBase N B (k+1)≤s.indices 31) (nodes : s.indices 131141+2*N≤s.indices 31)
    (xa : s.indices 130803+2*N≤s.indices 31) (ya : s.indices 130804+2*N≤s.indices 31) :
    let a:=arenaOf _ _ _ _ live
    let top:=a.R+2*N*(k+1)
    ∃ t f,execute readyFactors t s=some f ∧ Halted readyFactors f ∧ t≤18+1+(factorsClock a+11)+3 ∧
      MemoryFrame s f ∧ f.indices 131150=top ∧
      PencilPorts N (k+1) (s.indices 131141) a.K a.L a.R (s.indices 130803) (s.indices 130804) top f ∧
      let terms:=ledgerTerms (storedTerm N B f.memory) (recordBase N B 1) k f.memory
      smallMatrix (k+1) a.K f.memory=Matrix.diagonal (fun i=>(terms i).t) ∧
      leftMatrix N (k+1) a.L f.memory=(fun i j=>(terms i).b j) ∧
      rightMatrix N (k+1) a.R f.memory=(fun i j=>(terms j).a i) := by
  subst N k B
  intro a top
  obtain ⟨t,g,ex,h,ct,mem,ix,reg,ports,w,l,r⟩:=build_from_log s pc live nodes xa ya
  change t≤18+1+(factorsClock a+11) at ct
  let d:={g with pc:=0}
  let f:=run scratchArgs d
  have ep:=program_correct scratchArgs d rfl
  obtain ⟨new,keep⟩:=scratch_slots d
  have ready : f.indices 131150=top:=new.trans ports.arena
  have fm : f.memory=g.memory:=run_memory scratchArgs d
  have oldEnd : s.indices 31≤top:=by
    have lt : s.indices 31≤a.T:=by dsimp [a,arenaOf];omega
    dsimp only [top];have:=a.t_le_k;have:=a.k_le_l;have:=a.l_le_v;have:=a.v_le_r;omega
  have frame : MemoryFrame s f:=⟨fun i hi=>(congrFun fm i).trans (mem i hi),
    fun i hi cl ne=>(keep _ ne (by omega)).trans (ix _ hi (Or.inl cl)),
    fun i hi=>(congrFun (run_reals scratchArgs d) i).trans (reg i hi),by rwa [ready]⟩
  have all:=execute_sequence _ _ s g f t 2 ex h ep.1
  refine ⟨_,_,all,halted_sequence _ _ _ ep.2.1,by omega,⟨frame.mem,frame.ix,frame.reg,frame.scratch⟩,ready,?_,?_⟩
  · exact ⟨(keep _ (by decide) (by decide)).trans ports.dim,(keep _ (by decide) (by decide)).trans ports.rank,
      (keep _ (by decide) (by decide)).trans ports.node,(keep _ (by decide) (by decide)).trans ports.weight,
      (keep _ (by decide) (by decide)).trans ports.left,(keep _ (by decide) (by decide)).trans ports.right,
      (keep _ (by decide) (by decide)).trans ports.xptr,(keep _ (by decide) (by decide)).trans ports.yptr,
      (keep _ (by decide) (by decide)).trans ports.arena,ports.muLive,ports.weightLive,ports.leftLive,ports.rightLive,ports.xLive,ports.yLive⟩
  · dsimp only
    change smallMatrix _ _ f.memory=_ ∧ leftMatrix _ _ _ f.memory=_ ∧ rightMatrix _ _ _ f.memory=_
    rw [fm];exact ⟨w,l,r⟩

end NLARootBatch.Log.Pack
end
