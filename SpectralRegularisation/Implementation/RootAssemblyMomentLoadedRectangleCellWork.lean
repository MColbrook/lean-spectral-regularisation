module

public import SpectralRegularisation.Implementation.RootAssemblyMomentRectangleLabelPairWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentRectangleSweepWork
public import SpectralRegularisation.Implementation.RootBatchMomentIntegerCellWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def integerRectangleCell:=sequenceProgram decodeCellPair (sequenceProgram integerIndexedCell (program colTick))

theorem load_integer_rectangle_cell (s:MachineState)(pc:s.pc=0)(row col k i j rows cols src dst:ℕ)
    (rvalid:row<k)(cvalid:col<k)(ri:i<rows)(cj:j<cols)
    (stride:s.indices 185200=k)(bank:s.indices 185201=src)(rsize:s.indices 185202=rows)
    (csize:s.indices 185203=cols)(base:s.indices 185204=dst)(ii:s.indices 185205=i)(jj:s.indices 185206=j)
    (rword:s.memory (s.indices 190480+s.indices 185205)=(row:ℝ))
    (cword:s.memory (s.indices 190482+s.indices 185206)=(col:ℝ)):
    ∃t f,execute integerRectangleCell t s=some f ∧ Halted integerRectangleCell f ∧ t≤53+22*Nat.clog 2 k ∧
      (∀ part,f.memory (planeAddress dst (rows*cols) (i*cols+j) part)=s.memory (src+2*(col*k+row)+(if part then 1 else 0))) ∧
      (∀ x,x≠planeAddress dst (rows*cols) (i*cols+j) false → x≠planeAddress dst (rows*cols) (i*cols+j) true → f.memory x=s.memory x) ∧
      RectControls s f ∧ f.indices 185205=i ∧ f.indices 185206=j+1:=by
  obtain ⟨u,a,dec,hd,fee,ar,ac,mem,ak,rr⟩:=decode_cell_pair s pc row col k rvalid cvalid rword cword
  let a0:MachineState:={a with pc:=0}
  have keep (v:ℕ)(lo:185200≤v)(hi:v<185207):a0.indices v=s.indices v:=ak _ (by omega) (by simp;omega)
  have sizes:a0.indices 185202=rows ∧ a0.indices 185203=cols:=⟨(keep _ (by decide) (by decide)).trans rsize,(keep _ (by decide) (by decide)).trans csize⟩
  obtain ⟨b,copy,hb,wr,old,kb,rb⟩:=integer_indexed_cell a0 rfl (by rw [sizes.1,sizes.2];exact Nat.mul_pos (by omega) (by omega))
  have source:momentCellSource a0=src+2*(col*k+row):=by
    unfold momentCellSource
    rw [(keep _ (by decide) (by decide)).trans bank,(keep _ (by decide) (by decide)).trans stride]
    change src+2*(k*a.indices 185208+a.indices 185207)=_;rw [ar,ac,Nat.mul_comm k col]
  have dest(part:Bool):integerCellDestination a0 part=planeAddress dst (rows*cols) (i*cols+j) part:=by
    unfold integerCellDestination planeAddress
    rw [(keep _ (by decide) (by decide)).trans base,(keep _ (by decide) (by decide)).trans ii,
      (keep _ (by decide) (by decide)).trans jj,sizes.1,sizes.2];omega
  let b0:MachineState:={b with pc:=0}
  obtain ⟨inc,hh,_⟩:=program_correct colTick b0 rfl
  obtain ⟨updated,still,controls⟩:=col_tick_control b0
  let f:=relocateState decodeCellPair.length (relocateState integerIndexedCell.length (run colTick b0))
  have fm:f.memory=b.memory:=run_memory _ _
  have ai:a0.indices 185205=i:=(keep _ (by decide) (by decide)).trans ii
  have aj:a0.indices 185206=j:=(keep _ (by decide) (by decide)).trans jj
  refine ⟨_,f,execute_sequence _ _ _ _ _ _ _ dec hd (execute_sequence _ _ _ _ _ _ _ copy hb inc),
    halted_sequence _ _ _ (halted_sequence _ _ _ hh),?_,?_,?_,?_,still.trans ((kb _ (by decide)).trans ai),
    updated.trans (congrArg (fun x=>x+1) ((kb _ (by decide)).trans aj))⟩
  · change u+1+(18+1+2)≤_;omega
  · intro part;rw [fm,←dest,wr,source];exact congrFun mem _
  · intro x h0 h1;rw [fm,old x (by rwa [dest]) (by rwa [dest])];exact congrFun mem _
  · constructor
    · intro v hv
      obtain ⟨low,ex,a1,a2⟩:=hv
      exact (controls.indices v ⟨low,ex,a1,a2⟩).trans ((kb v (by omega)).trans
        (ak v low (by simp;omega)))
    · intro v hv;obtain ⟨low,ex⟩:=hv
      exact (controls.reals v ⟨low,ex⟩).trans ((rb v (by omega)).trans (rr v low))
end NLARootBatch.MomentConstruction
end
