module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetBlockWordsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAdvanceColumnWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetScanWritesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.MomentConstruction NLARootBatch.MomentGeometry
def stableRead(i:ℕ):Prop:=slotIKept i ∧ i≠193153
instance (i : ℕ) : Decidable (stableRead i) := inferInstanceAs (Decidable (_ ∧ _))
theorem block_from_stable (side:Bool) {a f:MachineState} (keep:∀ i,stableRead i → f.indices i=a.indices i):
    blockAt side f=blockAt side a:=by
  cases side <;>simp only [blockAt,atlasBasePort,atlasStridePort,Bool.false_eq_true,ite_false,ite_true,Block.mk.injEq] <;>
    exact ⟨keep _ (by decide), keep _ (by decide), keep _ (by decide), keep _ (by decide), keep _ (by decide), keep _ (by decide), keep _ (by decide), keep _ (by decide), keep _ (by decide), keep _ (by decide), keep _ (by decide), keep _ (by decide), keep _ (by decide), keep _ (by decide)⟩
def localRow(side:Bool):=Scan.code 193153 193145 (writeNextCol side)
theorem run_local_row (side:Bool)(a:MachineState)(pc:a.pc=0)(b:Block)(layout:blockAt side a=b)(live:b.Live)
    (i:ℕ)(row:a.indices 193152=i)(start:a.indices 193153=0):
    ∃ t f,execute (localRow side) t a=some f ∧ Halted (localRow side) f ∧ t≤37*b.cols+1 ∧
      Writes (b.address i) (b.entry a.memory i) (fun j=>j<b.cols) a f ∧ f.indices 193153=b.cols ∧
      (∀ k,stableRead k → f.indices k=a.indices k) ∧ ∀ k,k∉[191630,191631,191632] → f.registers k=a.registers k:=by
  let K:=fun (_:ℕ)(f:MachineState)=>(∀ k,stableRead k → f.indices k=a.indices k) ∧
    ∀ k,k∉[191630,191631,191632] → f.registers k=a.registers k
  let p:=b.address i
  let v:=b.entry a.memory i
  let use:=fun (_:ℕ)=>True
  have total:a.indices 193145=b.cols:=congrArg Block.cols layout
  have apart(x y:ℕ)(_hx:use x)(_hy:use y)(lt:x<y):p x+2≤p y ∨ p y+2≤p x:=by left;dsimp [p,Block.address];omega
  have step(j:ℕ)(s:MachineState)(lt:j<b.cols)(hist:K j s)(book:Writes p v (fun k=>use k ∧ k<j) a s)
      (jj:s.indices 193153=j)(size:s.indices 193145=b.cols):
      ∃ u f,execute (writeNextCol side) u {s with pc:=0}=some f ∧ Halted (writeNextCol side) f ∧ u≤35 ∧ K (j+1) f ∧
        Writes p v (fun k=>use k ∧ k=j) s f ∧ f.indices 193153=j+1 ∧ f.indices 193145=b.cols:=by
    let c:MachineState:={s with pc:=0}
    have base:blockAt side c=b:=(block_from_stable side hist.1).trans layout
    have ii:c.indices 193152=i:=(hist.1 _ (by decide)).trans row
    have addr:entryDestination c=p j:=by rw [slot_destination c side,base,ii,show c.indices 193153=j from jj]
    have keep(z:ℕ)(low:z<b.out):c.memory z=a.memory z:=book.outside z (fun k _=>by dsimp [p,Block.address];omega)
    have val:sourceEntry side c=v j:=by
      rw [slot_value,base,ii,show c.indices 193153=j from jj];exact b.entry_before live i j keep
    obtain ⟨u,f,run,hf,cost,word,mem,next,idx,regs⟩:=write_next_col side c rfl
    refine ⟨u,f,run,hf,cost,⟨fun k safe=>(idx k safe.1 safe.2).trans (hist.1 k safe),fun k safe=>(regs k safe).trans (hist.2 k safe)⟩,?_,next.trans (congrArg (·+1) jj),(idx _ (by decide) (by decide)).trans size⟩
    constructor
    · intro k h;rw [h.2,←addr,←val];exact word
    · intro z dont;obtain ⟨lo,hi⟩:=dont j ⟨trivial,rfl⟩;rw [←addr] at lo hi;exact mem z lo hi
  obtain ⟨t,f,run,hf,cost,hist,write,done,_⟩:=scan_distinct_writes 193153 193145 b.cols (writeNextCol side) p v use id
    (fun _=>35) K a apart step ⟨fun _ _=>rfl,fun _ _=>rfl⟩ start total
  have reset:{a with pc:=0}=a:=by rw [←pc]
  rw [reset] at run
  refine ⟨_,_,run,hf,by simpa [Nat.mul_comm] using cost,?_,done,hist.1,hist.2⟩
  have w : Writes p v (fun j=>j<b.cols) a f := write.mono (fun k=>by simp [use])
  exact ⟨w.done,w.outside⟩
end NLARootBatch.LocalTarget
end
