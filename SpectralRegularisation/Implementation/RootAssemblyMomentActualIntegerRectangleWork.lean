module

public import SpectralRegularisation.Implementation.RootAssemblyMomentLoadedRectangleCellWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
def integerRectangle (side:Bool):=sequenceProgram (program (rectArgs side)) (rectSweep integerRectangleCell)
def cellSourceValue (a:MachineState)(src k:ℕ)(row col:ℕ→ℕ)(part:Bool)(i j:ℕ):ℝ:=
  a.memory (src+2*(col j*k+row i)+(if part then 1 else 0))
theorem gather_integer_rectangle (side:Bool)(a:MachineState)(pc:a.pc=0)(k rows cols:ℕ)(row col:ℕ→ℕ)
    (stride:a.indices 187462=k)(rsize:a.indices 190481=rows)(csize:a.indices 190483=cols)
    (srcLive:a.indices (mantissaPort side)+2*(k*k)≤a.indices 31)
    (rLive:a.indices 190480+rows≤a.indices 31)(cLive:a.indices 190482+cols≤a.indices 31)
    (rword:∀i<rows,a.memory (a.indices 190480+i)=(row i:ℝ) ∧ row i<k)
    (cword:∀j<cols,a.memory (a.indices 190482+j)=(col j:ℝ) ∧ col j<k):
    let dst:=a.indices 31
    let src:=a.indices (mantissaPort side)
    ∃t f,execute (integerRectangle side) t a=some f ∧ Halted (integerRectangle side) f ∧
      t≤rows*(cols*(55+22*Nat.clog 2 k)+7)+13 ∧
      (∀ i<rows,∀ j<cols,∀ part,f.memory (planeAddress dst (rows*cols) (i*cols+j) part)=cellSourceValue a src k row col part i j) ∧
      (∀ x,x<dst → f.memory x=a.memory x) ∧ f.indices 185202=rows ∧ f.indices 185203=cols ∧ f.indices 185204=dst ∧ f.indices 31=dst+2*(rows*cols) ∧
      (∀ v,rectIndex v → v∉(rectArgs side).map destination → f.indices v=a.indices v) ∧
      (∀ v,rectReal v → f.registers v=a.registers v):=by
  intro dst src
  let h:=run (rectArgs side) a
  obtain ⟨header,hh,hk,hsrc,hr,hc,hd,hi,hj,ht,hm,hre,hiFrame⟩:=rectangle_header side a pc
  let V:=cellSourceValue a src k row col
  have Hk:h.indices 185200=k:=hk.trans stride
  have HR:h.indices 185202=rows:=hr.trans rsize
  have HC:h.indices 185203=cols:=hc.trans csize
  have rbase:h.indices 190480=a.indices 190480:=hiFrame _ (by cases side <;> decide)
  have cbase:h.indices 190482=a.indices 190482:=hiFrame _ (by cases side <;> decide)
  have step(i j:ℕ)(b:MachineState)(ri:i<rows)(cj:j<cols)(ctl:RectControls h b)
      (data:RectangleMemory dst rows cols (i*cols+j) h.memory V b)(ii:b.indices 185205=i)(jj:b.indices 185206=j):
      ∃t f,execute integerRectangleCell t {b with pc:=0}=some f ∧ Halted integerRectangleCell f ∧
        t≤53+22*Nat.clog 2 k ∧ RectControls h f ∧ RectangleMemory dst rows cols (i*cols+j+1) h.memory V f ∧
        f.indices 185205=i ∧ f.indices 185206=j+1:=by
    have br:b.indices 190480=a.indices 190480:=(ctl.indices _ (by decide)).trans rbase
    have bc:b.indices 190482=a.indices 190482:=(ctl.indices _ (by decide)).trans cbase
    have rw0:b.memory (b.indices 190480+b.indices 185205)=(row i:ℝ):=by
      rw [br,ii];exact (data.old _ (by dsimp [dst];omega)).trans ((congrFun hm _).trans (rword _ ri).1)
    have cw0:b.memory (b.indices 190482+b.indices 185206)=(col j:ℝ):=by
      rw [bc,jj];exact (data.old _ (by dsimp [dst];omega)).trans ((congrFun hm _).trans (cword _ cj).1)
    obtain ⟨t,f,ex,done,cost,put,mem,frame,ni,nj⟩:=load_integer_rectangle_cell {b with pc:=0} rfl (row i) (col j) k i j rows cols src dst
      (rword _ ri).2 (cword _ cj).2 ri cj ((ctl.indices _ (by decide)).trans Hk) ((ctl.indices _ (by decide)).trans hsrc)
      ((ctl.indices _ (by decide)).trans HR) ((ctl.indices _ (by decide)).trans HC) ((ctl.indices _ (by decide)).trans hd) ii jj rw0 cw0
    have before:=row_cell_range (cword _ cj).2 (rword _ ri).2
    have actual(part:Bool):f.memory (planeAddress dst (rows*cols) (i*cols+j) part)=V part i j:=by
      apply (put part).trans
      change b.memory _=a.memory _
      apply (data.old _ ?_).trans (congrFun hm _)
      cases part <;> dsimp [dst,src] <;>omega
    exact ⟨t,f,ex,done,cost,rect_controls_trans ctl ⟨frame.indices,frame.reals⟩,
      data.new_cell ri cj actual mem,ni,nj⟩
  obtain ⟨t,f,go,done,cost,final,rect⟩:=run_rectangle_sweep integerRectangleCell h rows cols dst (53+22*Nat.clog 2 k) V HR HC hi hj step
  let g:=relocateState (program (rectArgs side)).length f
  refine ⟨_,g,execute_sequence _ _ _ _ _ _ _ header hh go,halted_sequence _ _ _ done,?_,?_,?_,
    (final.indices _ (by decide)).trans HR,(final.indices _ (by decide)).trans HC,(final.indices _ (by decide)).trans hd,?_,?_,?_⟩
  · change 11+1+t≤_;have fee:53+22*Nat.clog 2 k+2=55+22*Nat.clog 2 k:=by omega
    rw [fee] at cost;omega
  · intro i ri j cj part;exact rect.past _ ri _ cj (row_cell_range ri cj) part
  · intro x hx;exact (rect.old _ hx).trans (congrFun hm x)
  · exact (final.indices _ (by decide)).trans (by simpa [dst,rsize,csize] using ht)
  · intro v hv no;exact (final.indices _ hv).trans (hiFrame _ no)
  · intro v hv;exact (final.reals _ hv).trans (congrFun hre v)
end NLARootBatch.MomentConstruction
end
