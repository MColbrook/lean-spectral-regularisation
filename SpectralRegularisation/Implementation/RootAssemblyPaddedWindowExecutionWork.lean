module


public import SpectralRegularisation.Implementation.RootAssemblyRawZeroSquareWork
public import SpectralRegularisation.Implementation.RootAssemblyRowCopyAllFramesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisWrite
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAStridedRowCopyProgram
open NLARootAssemblyRowCopyFrame

/-- Inputs are the order, source stride, first row and column, source and
destination in index registers 150144–150149. The parent order is 150082. -/
def patchArgs : List Assignment := [
  .literal 40 0,.literal 41 2,
  .add 0 150144 40,.add 1 150144 40,.add 2 150145 40,.add 3 150082 40,
  .add 15 150148 40,.mul 42 150146 150082,.add 42 42 150147,.mul 42 42 41,.add 16 150149 42]
def copyWindow := sequenceProgram (program patchArgs) rowCopyProgram
def padWindow := sequenceProgram clearSquare copyWindow

theorem patch_args (s:MachineState) :
    let a:=run patchArgs {s with pc:=0}
    a.indices 0=s.indices 150144 ∧ a.indices 1=s.indices 150144 ∧
    a.indices 2=s.indices 150145 ∧ a.indices 3=s.indices 150082 ∧
    a.indices 15=s.indices 150148 ∧
    a.indices 16=s.indices 150149+2*(s.indices 150146*s.indices 150082+s.indices 150147) := by
  intro a
  simp [a,patchArgs,run,applyAssignment,destination,value,Nat.mul_comm 2]

/-- The allocated parent contains the original source words inside its
square and zeros outside. The word frame also preserves every external
memory location; row strides and offsets are ordinary runtime indices. -/
theorem pad_window (s : MachineState) :
    let n:=s.indices 150082
    let k:=s.indices 150144
    let stride:=s.indices 150145
    let r₀:=s.indices 150146
    let c₀:=s.indices 150147
    let source:=s.indices 150148
    let dest:=s.indices 150149
    r₀+k≤n → c₀+k≤n → k≤stride → source+k*(2*stride)≤dest →
    ∃ t f,execute padWindow t {s with pc:=0}=some f ∧ Halted padWindow f ∧
      t≤8*(n*n)+k*(12*k+16)+49 ∧
      (∀ i j:Fin n,∀ b,b<2 → f.memory (dest+2*(i.val*n+j.val)+b)=
        if r₀≤ i.val ∧ i.val<r₀+k ∧ c₀≤ j.val ∧ j.val<c₀+k then
          s.memory (source+2*((i.val-r₀)*stride+(j.val-c₀))+b) else 0) ∧
      (∀ j,j<dest ∨ dest+2*(n*n)≤j → f.memory j=s.memory j) ∧
      (∀ j,47200≤j → f.indices j=s.indices j) ∧
      (∀ j,9≤j → f.registers j=s.registers j) := by
  intro n k stride r₀ c₀ source dest height width sourceWidth separate
  obtain ⟨t₀,z,ez,hz,ztime,zeros,zframe,zidx,zreg⟩:=clear_square s
  change t₀≤8*(n*n)+11 at ztime
  change ∀ j,j<dest ∨ dest+2*(n*n)≤j → z.memory j=s.memory j at zframe
  let a:=run patchArgs {z with pc:=0}
  have cfg:=program_correct patchArgs {z with pc:=0} rfl
  have data:=patch_args z
  have hd:a.indices 0=k ∧ a.indices 1=k ∧ a.indices 2=stride ∧ a.indices 3=n ∧
      a.indices 15=source ∧ a.indices 16=dest+2*(r₀*n+c₀):= by
    simpa only [k,stride,n,source,dest,r₀,c₀,zidx _ (by decide : 47200≤150144),
      zidx _ (by decide : 47200≤150145),zidx _ (by decide : 47200≤150082),
      zidx _ (by decide : 47200≤150146),zidx _ (by decide : 47200≤150147),
      zidx _ (by decide : 47200≤150148),zidx _ (by decide : 47200≤150149)] using data
  let output:=dest+2*(r₀*n+c₀)
  obtain ⟨t,f,ex,hf,_,time,copied,_,_,_,_,safe,fidx,freg⟩:=
    row_copy_frame k k stride n source output {a with pc:=0} rfl hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
      hd.2.2.2.2.1 hd.2.2.2.2.2 sourceWidth (by omega) (Or.inl (by dsimp [output];omega))
  have er:=execute_sequence (program patchArgs) rowCopyProgram {z with pc:=0} a f _ _ cfg.1 cfg.2.1 ex
  have hr:Halted copyWindow (relocateState (program patchArgs).length f):=halted_sequence _ _ _ hf
  have full:=execute_sequence clearSquare copyWindow {s with pc:=0} z _ _ _ ez hz er
  have am:a.memory=z.memory:=run_memory _ _
  have ar:a.registers=z.registers:=run_reals _ _
  refine ⟨_,_,full,halted_sequence _ _ _ hr,?_,?_,?_,?_,?_⟩
  · have size:patchArgs.length=11:=rfl
    change t₀+1+(patchArgs.length+1+t)≤_
    omega
  · intro i j b hb
    change f.memory _=_
    have words:=window_word (r₀:=r₀) (c₀:=c₀) (dest:=dest) (source:=source) (srcStride:=stride)
      width a.memory f.memory (by simpa only [am] using zeros) copied safe i j b hb
    rw [words]
    split_ifs with inside
    · have low:=source_lane_lt sourceWidth (i.val-r₀) (j.val-c₀) b (by omega) (by omega) hb
      have prior:source+2*((i.val-r₀)*stride+(j.val-c₀))+b<dest:=by omega
      exact (congrFun am _).trans (zframe _ (Or.inl prior))
    · rfl
  · intro j hj
    exact (safe j (allocation_frame height width hj)).trans ((congrFun am _).trans (zframe _ hj))
  · intro j hj
    have unchanged:a.indices j=z.indices j:=by apply run_index_outside;simp [patchArgs,destination];omega
    exact (fidx j (by omega)).trans (unchanged.trans (zidx _ hj))
  · intro j hj
    have keeps:=NLARealRegisterFrames.execute_keeps_large_reals rowCopyProgram 9 _ {a with pc:=0} f
      (by unfold NLARealRegisterFrames.programRealWritesBelow;decide) ex j hj
    exact keeps.trans ((congrFun ar _).trans (zreg _ (by omega)))

end NLARootAssemblyBasisWrite
end
