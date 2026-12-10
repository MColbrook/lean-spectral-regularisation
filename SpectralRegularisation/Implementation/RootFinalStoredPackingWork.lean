module

public import SpectralRegularisation.Implementation.RootFinalStoredCopyWork
public import SpectralRegularisation.Implementation.RootFinalStoredStagesWork

@[expose] public section

/-! Pack the high perturbation, original eigenvalues and two basis matrices.
Three disjoint upward copies preserve all old input arrays. One final
copy publishes the complete block and may overwrite the original inputs. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFinalStoredOutput
open Matrix DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLARootFinalAssemblyViews
  NLAUniformMatrixScheduler

def packSources : List Program := [copyProgram 50007 50004 50009,copyProgram 50006 50002 50010,
    copyProgram 50006 50003 50011,copyProgram 50015 50005 50050]
def packSize := programSize packSources
def packProgram := chainCode packSources 0 packSize++[.halt]
def packClock (g : Layout) : ℕ := (4+(6*g.vector+6))+(4+(6*g.square+6))+
    (4+(6*g.square+6))+(4+(6*g.count+6))+4

theorem pack_fields {g : Layout} (s : MachineState) (pc : s.pc=0) (bs : Book g s) (live : Live g) :
    ∃ t f,execute packProgram t s=some f ∧ Halted packProgram f ∧ t ≤ packClock g ∧
      (decodeOutput g.n f.memory).perturbation=readMatrix s.memory g.front g.n ∧
      (decodeOutput g.n f.memory).eigenvalues=(fun i : Fin g.n=>readComplex s.memory g.z i.val) ∧
      (decodeOutput g.n f.memory).eigenbasis=readMatrix s.memory g.x g.n ∧
      (decodeOutput g.n f.memory).inverseEigenbasis=readMatrix s.memory g.w g.n := by
  have ez : g.front+g.square=g.zHigh:=rfl
  have zx : g.zHigh+g.vector=g.xHigh:=rfl
  have xw : g.xHigh+g.square=g.wHigh:=rfl
  obtain ⟨ta,a,aa⟩:=copy_call s pc bs 50007 50004 50009 (by decide) (by decide) (by decide)
    (by rw [bs.zHigh,bs.vector,bs.z];right;have:=live.z;omega)
  rw [bs.vector,bs.z,bs.zHigh] at aa
  let a0:={a with pc:=0}
  have ba : Book g a0:=bs.transfer aa.indices
  obtain ⟨tb,b,bb⟩:=copy_call a0 rfl ba 50006 50002 50010 (by decide) (by decide) (by decide)
    (by rw [ba.xHigh,ba.square,ba.x];right;have:=live.x;omega)
  rw [ba.square,ba.x,ba.xHigh] at bb
  let b0:={b with pc:=0}
  have bc : Book g b0:=ba.transfer bb.indices
  obtain ⟨tc,c,cc⟩:=copy_call b0 rfl bc 50006 50003 50011 (by decide) (by decide) (by decide)
    (by rw [bc.wHigh,bc.square,bc.w];right;have:=live.w;omega)
  rw [bc.square,bc.w,bc.wHigh] at cc
  let c0:={c with pc:=0}
  have bd : Book g c0:=bc.transfer cc.indices
  obtain ⟨td,d,dd⟩:=copy_call c0 rfl bd 50015 50005 50050 (by decide) (by decide) (by decide)
    (by rw [bd.count,bd.front,bd.zero];left;simpa only [Nat.zero_add] using live.output)
  rw [bd.count,bd.front,bd.zero] at dd
  have pa : Lower g.zHigh s a0:=fun i hi=>aa.outside i (Or.inl hi)
  have pb : Lower g.xHigh a0 b0:=fun i hi=>bb.outside i (Or.inl hi)
  have pc' : Lower g.wHigh b0 c0:=fun i hi=>cc.outside i (Or.inl hi)
  have pab : Lower g.zHigh s b0:=fun i hi=>(pb i (by omega)).trans (pa i hi)
  have pac : Lower g.zHigh s c0:=fun i hi=>(pc' i (by omega)).trans (pab i hi)
  have pbc : Lower g.xHigh a0 c0:=fun i hi=>(pc' i (by omega)).trans (pb i hi)
  have ev:=readMatrix_below_frame g.n g.front g.zHigh s.memory c0.memory (le_of_eq ez) pac
  have av:=readVector_of_words g.n g.z g.zHigh s.memory a.memory aa.values
  have bv:=readMatrix_of_words g.n g.x g.xHigh a0.memory b.memory bb.values
  have cv:=readMatrix_of_words g.n g.w g.wHigh b0.memory c.memory cc.values
  have zkeep:=readVector_below_frame g.n g.zHigh g.xHigh a0.memory c0.memory (le_of_eq zx) pbc
  have xkeep:=readMatrix_below_frame g.n g.xHigh g.wHigh b0.memory c0.memory (le_of_eq xw) pc'
  have xsrc:=readMatrix_below_frame g.n g.x g.zHigh s.memory a0.memory (by have:=live.x;change g.x+g.square ≤ _;omega) pa
  have wsrc:=readMatrix_below_frame g.n g.w g.zHigh s.memory b0.memory (by have:=live.w;change g.w+g.square ≤ _;omega) pab
  obtain ⟨de,dz,dx,dw⟩:=decoded_copy g c0.memory d.memory dd.values
  let ticks:=ta+1+(tb+1+(tc+1+(td+1+0)))
  have start : {s with pc:=0}=s := by rw [←pc]
  have trace : ChainExecution packSources s ticks d :=
    .cons _ _ s a d ta _ (start.symm ▸ aa.run) aa.halt
      (.cons _ _ a b d tb _ bb.run bb.halt (.cons _ _ b c d tc _ cc.run cc.halt
        (.cons _ [] c d d td 0 dd.run dd.halt (.nil d))))
  have ex:=NLARootChargedChainEndpoint.chain_executes packSources packSize (by simp [packSources]) s d ticks pc trace
  let f:={d with pc:=packSize}
  have halt : Halted packProgram f := by
    have stop:=instruction_at_prefix (chainCode packSources 0 packSize) [] .halt
    rw [chainCode_length] at stop
    simpa only [Halted,packProgram,packSize,f,programSize] using stop
  refine ⟨ticks,f,ex,halt,?_,de.trans ev,dz.trans (zkeep.trans av),dx.trans (xkeep.trans (bv.trans xsrc)),dw.trans (cv.trans wsrc)⟩
  have ca:=aa.clock;have cb:=bb.clock;have cd:=cc.clock;have ce:=dd.clock
  dsimp only [ticks,packClock];omega

end NLARootFinalStoredOutput
end
