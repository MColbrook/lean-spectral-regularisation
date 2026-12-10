module

public import SpectralRegularisation.Implementation.RootBatchWidenRowWordValueWork
public import SpectralRegularisation.Implementation.RootBatchMomentConsecutiveRowsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.MomentEmbed
open DeterministicSpectralRegularisation NLALocalIterationMixedMomentLoopCode
def sweepRegs (cursor k:ℕ):Prop:=rowKeeps k ∧ k≠cursor
theorem programmed_rows (mode:RowKind)(cursor limit one n m B:ℕ)(V:ℕ→ℂ)(a:MachineState)
    (pc:a.pc=0)(start:a.indices cursor=0)(bound:a.indices limit=n)(unit:a.indices one=1)
    (kc:rowKeeps cursor)(kb:sweepRegs cursor limit)(ku:sweepRegs cursor one)
    (sized:a.indices 187500=m)(ks:sweepRegs cursor 187500)
    (meaning:∀ j (b:MachineState),j<n → b.indices cursor=j → RowFrame (sweepRegs cursor) realKeeps a b →
      WordBlock a.memory b.memory B (j*(m+1)) V →
      (copyCount mode m=0 ∨ rowSource mode b+2*copyCount mode m≤rowOutput mode b) ∧
      rowOutput mode b=B+2*(j*(m+1)) ∧ ∀ k,k<m+1 → physicalRowValue mode b k=V (j*(m+1)+k)):
    ∃ t f,execute (code cursor limit one (physicalRow mode)) t a=some f ∧ Halted (code cursor limit one (physicalRow mode)) f ∧
      t≤n*(19*m+62)+1 ∧ RowFrame (sweepRegs cursor) realKeeps a f ∧ WordBlock a.memory f.memory B (n*(m+1)) V:=by
  apply consecutive_rows (physicalRow mode) cursor limit one n (m+1) (19*m+60) B V (sweepRegs cursor) realKeeps
    (by intro h;exact h.2 rfl) kb ku a pc start bound unit
  intro j b hj cur frame words
  have width:b.indices 187500=m:=(frame.ix _ ks).trans sized
  obtain ⟨sep,addr,good⟩:=meaning j b hj cur frame words
  let c:={b with pc:=0}
  obtain ⟨t,f,run,hh,time,hhw⟩:=physical_moment_row mode c rfl (by change copyCount mode (b.indices 187500)=0 ∨ rowSource mode b+2*copyCount mode (b.indices 187500)≤rowOutput mode b;rw [width];exact sep)
  have block:=hhw.block
  change WordBlock b.memory f.memory (rowOutput mode b) (b.indices 187500+1) (physicalRowValue mode b) at block
  rw [width,addr] at block
  exact ⟨_,_,run,hh,by simpa [c,width] using time,(hhw.high cursor kc.1 kc.2).trans cur,
    ⟨fun k h=>hhw.high k h.1.1 h.1.2,fun k h=>hhw.reals k h.1 h.2⟩,block.changeValues good⟩
end NLARootBatch.MomentEmbed
end
