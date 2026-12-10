module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAdvanceRowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.MomentConstruction
open NLANaturalIndexCode NLABalancedRecoveryStageSequence
def scanLocalBlock (side:Bool):=Scan.code 193152 193144 (advanceLocalRow side)
theorem scan_local_block (side:Bool)(a:MachineState)(pc:a.pc=0)(b:Block)(layout:blockAt side a=b)
    (live:b.Live)(zero:a.indices 193152=0):
    ∃ t f, execute (scanLocalBlock side) t a=some f ∧ Halted (scanLocalBlock side) f ∧
      t≤b.rows*(37*b.cols+8)+1 ∧
      Writes (fun ij:ℕ×ℕ=>b.address ij.1 ij.2) (fun ij=>b.entry a.memory ij.1 ij.2)
        (fun ij=>ij.2<b.cols ∧ ij.1<b.rows) a f ∧ f.indices 193152=b.rows ∧
      (∀ k,blockKept k → f.indices k=a.indices k) ∧ ∀ k,k∉[191630,191631,191632] → f.registers k=a.registers k:=by
  let K:=fun (_:ℕ)(f:MachineState)=>(∀ k,blockKept k → f.indices k=a.indices k) ∧
    ∀ k,k∉[191630,191631,191632] → f.registers k=a.registers k
  let p:=fun ij:ℕ×ℕ=>b.address ij.1 ij.2
  let v:=fun ij:ℕ×ℕ=>b.entry a.memory ij.1 ij.2
  let use:=fun ij:ℕ×ℕ=>ij.2<b.cols
  have total:a.indices 193144=b.rows:=congrArg Block.rows layout
  have apart(x y:ℕ×ℕ)(hx:use x)(_hy:use y)(h:x.1<y.1):p x+2≤p y ∨ p y+2≤p x:=
    Or.inl (b.next_row _ _ _ _ live.fit h hx)
  have step(i:ℕ)(s:MachineState)(lt:i<b.rows)(hist:K i s)(book:Writes p v (fun k=>use k ∧ k.1 < i) a s)
      (ii:s.indices 193152=i)(size:s.indices 193144=b.rows):
      ∃ u f,execute (advanceLocalRow side) u {s with pc:=0}=some f ∧ Halted (advanceLocalRow side) f ∧
        u≤37*b.cols+6 ∧ K (i+1) f ∧ Writes p v (fun k=>use k ∧ k.1=i) s f ∧
        f.indices 193152=i+1 ∧ f.indices 193144=b.rows:=by
    let c:MachineState:={s with pc:=0}
    have lay:blockAt side c=b:=(block_from_kept side hist.1).trans layout
    have keep(z:ℕ)(low:z<b.out):c.memory z=a.memory z:=book.outside z (fun k _=>by dsimp [p,Block.address];omega)
    obtain ⟨u,f,run,hf,cost,w,next,idx,regs⟩:=advance_local_row side c rfl b lay live i ii
    refine ⟨u,f,run,hf,cost,⟨fun k safe=>(idx k safe).trans (hist.1 k safe),fun k safe=>(regs k safe).trans (hist.2 k safe)⟩,?_,next,(idx _ (by decide)).trans size⟩
    constructor
    · rintro ⟨r,j⟩ ⟨js,rfl⟩
      exact (w.done j js).trans (b.entry_before live _ _ keep)
    · intro z away
      exact w.outside z (fun j hj=>away (i,j) ⟨hj,rfl⟩)
  obtain ⟨t,f,ex,hf,cost,hist,w,done,_⟩:=scan_distinct_writes 193152 193144 b.rows (advanceLocalRow side)
    p v use Prod.fst (fun _=>37*b.cols+6) K a apart step ⟨fun _ _=>rfl,fun _ _=>rfl⟩ zero total
  have reset:{a with pc:=0}=a:=by rw [←pc]
  rw [reset] at ex
  have price : t≤b.rows*(37*b.cols+8)+1:=by simpa [Nat.add_assoc] using cost
  exact ⟨_,_,ex,hf,price,⟨w.done,w.outside⟩,done,hist.1,hist.2⟩
def localBlock (side:Bool):=sequenceProgram (program (zeroLocal 193152)) (scanLocalBlock side)
theorem materialize_local_block (side:Bool)(a:MachineState)(pc:a.pc=0)(b:Block)(layout:blockAt side a=b)(live:b.Live):
    ∃ t f, execute (localBlock side) t a=some f ∧ Halted (localBlock side) f ∧
      t≤b.rows*(37*b.cols+8)+3 ∧
      Writes (fun ij:ℕ×ℕ=>b.address ij.1 ij.2) (fun ij=>b.entry a.memory ij.1 ij.2)
        (fun ij=>ij.2<b.cols ∧ ij.1<b.rows) a f ∧ f.indices 193152=b.rows ∧
      (∀ k,blockKept k → f.indices k=a.indices k) ∧ ∀ k,k∉[191630,191631,191632] → f.registers k=a.registers k:=by
  have init:=program_correct (zeroLocal 193152) a pc
  let c:MachineState:={run (zeroLocal 193152) a with pc:=0}
  obtain ⟨zero,others⟩:=zero_local 193152 a
  have mc:c.memory=a.memory:=run_memory _ _
  have layout':blockAt side c=b:=(block_from_kept side (fun k safe=>others k safe.2)).trans layout
  obtain ⟨t,f,run,hf,price,w,endRow,idx,regs⟩:=scan_local_block side c rfl b layout' live zero
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ init.1 init.2.1 run,halted_sequence _ _ _ hf,?_,?_,endRow,?_,?_⟩
  · change 1+1+t≤_;omega
  · rw [mc] at w; exact ⟨w.done,fun z hz=>(w.outside z hz).trans (congrFun mc z)⟩
  · intro k safe;exact (idx k safe).trans (others k safe.2)
  · intro k safe;exact (regs k safe).trans (congrFun (run_reals (zeroLocal 193152) a) k)
end NLARootBatch.LocalTarget
end
