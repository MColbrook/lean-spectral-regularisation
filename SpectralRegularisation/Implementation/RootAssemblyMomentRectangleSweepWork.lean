module

public import SpectralRegularisation.Implementation.RootAssemblyMomentRectangleMemoryWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentRectangleHeaderWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Packed

abbrev rectIndex (i:ℕ):Prop:=5≤ i ∧ (i<185205 ∨ 185220≤ i) ∧ i≠187470 ∧ i≠187471
abbrev rectReal (i:ℕ):Prop:=4≤ i ∧ (i<185210 ∨ 185230≤ i)
structure RectControls (a f:MachineState):Prop where
  indices : ∀ i,rectIndex i → f.indices i=a.indices i
  reals : ∀ i,rectReal i → f.registers i=a.registers i

def rowTick:List Assignment:=[.literal 185206 0,.literal 187471 1,.add 185205 185205 187471]
def colTick:List Assignment:=[.literal 187471 1,.add 185206 185206 187471]
def rectRow (body:Program):=sequenceProgram (Scan.code 185206 185203 body) (program rowTick)
def rectSweep (body:Program):=Scan.code 185205 185202 (rectRow body)

theorem rect_controls_trans {a f g:MachineState}(af:RectControls a f)(fg:RectControls f g):RectControls a g:=
  ⟨fun i hi=>(fg.indices i hi).trans (af.indices i hi),fun i hi=>(fg.reals i hi).trans (af.reals i hi)⟩

theorem row_tick_control (a:MachineState):
    let f:=run rowTick a
    f.indices 185205=a.indices 185205+1 ∧ f.indices 185206=0 ∧ RectControls a f:=by
  intro f;refine ⟨?_,?_,?_,fun i _=>congrFun (run_reals _ _) i⟩
  · simp [f,run,rowTick,applyAssignment,destination,value]
  · simp [f,run,rowTick,applyAssignment,destination,value]
  · intro i hi;obtain ⟨_,h,_,out⟩:=hi
    apply run_index_outside;intro z hz eq
    have outside:i∉rowTick.map destination:=by simp [rowTick,destination];omega
    exact outside (List.mem_map.mpr ⟨z,hz,eq.symm⟩)

theorem col_tick_control (a:MachineState):
    let f:=run colTick a
    f.indices 185206=a.indices 185206+1 ∧ f.indices 185205=a.indices 185205 ∧ RectControls a f:=by
  intro f;refine ⟨?_,?_,?_,fun i _=>congrFun (run_reals _ _) i⟩
  · simp [f,run,colTick,applyAssignment,destination,value]
  · simp [f,run,colTick,applyAssignment,destination,value]
  · intro i hi;obtain ⟨_,h,_,out⟩:=hi
    apply run_index_outside;intro z hz eq
    have outside:i∉colTick.map destination:=by simp [colTick,destination];omega
    exact outside (List.mem_map.mpr ⟨z,hz,eq.symm⟩)

theorem run_rectangle_sweep (body:Program)(s:MachineState)(rows cols dst fee:ℕ)(V:Bool→ℕ→ℕ→ℝ)
    (nrow:s.indices 185202=rows)(ncol:s.indices 185203=cols)
    (initrow:s.indices 185205=0)(initcol:s.indices 185206=0)
    (step:∀ (i j:ℕ)(a:MachineState),i<rows → j<cols →
      RectControls s a → RectangleMemory dst rows cols (i*cols+j) s.memory V a →
      a.indices 185205=i → a.indices 185206=j →
      ∃ t f,execute body t {a with pc:=0}=some f ∧ Halted body f ∧ t≤fee ∧
        RectControls s f ∧ RectangleMemory dst rows cols (i*cols+j+1) s.memory V f ∧
        f.indices 185205=i ∧ f.indices 185206=j+1):
    ∃ t f,execute (rectSweep body) t {s with pc:=0}=some f ∧ Halted (rectSweep body) f ∧
      t≤rows*(cols*(fee+2)+7)+1 ∧ RectControls s f ∧ RectangleMemory dst rows cols (rows*cols) s.memory V f:=by
  let I:=fun i a=>RectControls s a ∧ RectangleMemory dst rows cols (i*cols) s.memory V a ∧ a.indices 185206=0
  have start:I 0 s:=⟨⟨fun _ _=>rfl,fun _ _=>rfl⟩,by simpa using rectangle_memory_start dst rows cols s V,initcol⟩
  have rowStep(i:ℕ)(a:MachineState)(ri:i<rows)(ready:I i a)(ai:a.indices 185205=i)(ar:a.indices 185202=rows):
      ∃ t f,execute (rectRow body) t {a with pc:=0}=some f ∧ Halted (rectRow body) f ∧
        t≤cols*(fee+2)+5 ∧ I (i+1) f ∧ f.indices 185205=i+1 ∧ f.indices 185202=rows:=by
    let J:=fun j a=>RectControls s a ∧ RectangleMemory dst rows cols (i*cols+j) s.memory V a ∧ a.indices 185205=i
    have cells(j:ℕ)(b:MachineState)(hlab:j<cols)(cur:J j b)(bj:b.indices 185206=j)(_bw:b.indices 185203=cols):
        ∃ t f,execute body t {b with pc:=0}=some f ∧ Halted body f ∧ t≤fee ∧ J (j+1) f ∧
          f.indices 185206=j+1 ∧ f.indices 185203=cols:=by
      obtain ⟨t,f,ex,hh,cost,ctl,data,ix,jx⟩:=step i j b ri hlab cur.1 cur.2.1 cur.2.2 bj
      exact ⟨t,f,ex,hh,cost,⟨ctl,by simpa [Nat.add_assoc] using data,ix⟩,jx,(ctl.indices _ (by decide)).trans ncol⟩
    obtain ⟨u,b,go,hb,clock,curr,jb,nb⟩:=scan_forward 185206 185203 cols fee body J cells a
      ⟨ready.1,by simpa using ready.2.1,ai⟩ ready.2.2 ((ready.1.indices _ (by decide)).trans ncol)
    let b0:MachineState:={b with pc:=0}
    obtain ⟨tail,ht,_⟩:=program_correct rowTick b0 rfl
    obtain ⟨ii,jj,ctl⟩:=row_tick_control b0
    let f:=relocateState (Scan.code 185206 185203 body).length (run rowTick b0)
    have same:RectControls s f:=rect_controls_trans curr.1 ⟨ctl.indices,ctl.reals⟩
    have words:RectangleMemory dst rows cols ((i+1)*cols) s.memory V f:=by
      rw [Nat.succ_mul];exact curr.2.1.copy (run_memory _ _)
    refine ⟨_,f,execute_sequence _ _ _ _ _ _ _ go hb tail,halted_sequence _ _ _ ht,?_,⟨same,words,jj⟩,
      ii.trans (congrArg (fun x=>x+1) curr.2.2),(same.indices _ (by decide)).trans nrow⟩
    change u+1+3≤_;omega
  obtain ⟨t,f,go,hh,cost,finish,_,_⟩:=scan_forward 185205 185202 rows (cols*(fee+2)+5) (rectRow body) I
    rowStep s start initrow nrow
  refine ⟨t,_,go,hh,?_,⟨finish.1.indices,finish.1.reals⟩,finish.2.1.copy rfl⟩
  exact cost
end NLARootBatch.MomentConstruction
end
