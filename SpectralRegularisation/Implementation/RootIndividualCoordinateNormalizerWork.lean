module

public import SpectralRegularisation.Implementation.RootFirstIndividualUpdateArgsWork
public import SpectralRegularisation.Implementation.VectorNormalizationRootWork
public import SpectralRegularisation.Implementation.VectorProjectionEuclideanWork

@[expose] public section

/-! A fixed, framed normalization call reading the dimension and the
source and destination addresses from high caller registers. The stored
denominator is the one used for every complex output word. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualCoordinateCall
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLAVectorProjectionEuclidean

def args (src dst : ℕ) : List Assignment :=
  [.literal 59601 0,.add 59000 128310 59601,.add 59001 src 59601,.literal 59002 1,.add 59600 dst 59601]

def save (reg : ℕ) : Program := [.mul reg 70 78 1,.halt]

def saved (reg : ℕ) (s : MachineState) : MachineState :=
  {s with pc:=1,registers:=Function.update s.registers reg (s.registers 70*s.registers 78)}

theorem save_exec (reg : ℕ) (s : MachineState) (pc : s.pc=0) :
    execute (save reg) 1 s=some (saved reg s) ∧ Halted (save reg) (saved reg s) := by
  constructor
  · simp [execute,step,save,saved,pc]
  · rfl

def kernel (src dst reg : ℕ) : Program :=
  sequenceProgram (sequenceProgram (program (args src dst)) NLAVectorNormalizationProgram.normalizationProgram) (save reg)

theorem args_ready (src dst : ℕ) (s : MachineState) (hs : 90000≤src) (hd : 90000≤dst) :
    let f:=run (args src dst) s
    f.indices 59000=s.indices 128310 ∧ f.indices 59001=s.indices src ∧ f.indices 59002=1 ∧
      f.indices 59600=s.indices dst := by
  simp [args,run,applyAssignment,destination,value,Function.update,show src≠59000 by omega,
    show src≠59601 by omega,show dst≠59000 by omega,show dst≠59001 by omega,show dst≠59002 by omega,
    show dst≠59601 by omega]

theorem normalize (src dst reg : ℕ) (s : MachineState) (pc : s.pc=0) (hs : 90000≤src) (hd : 90000≤dst)
    (hn : s.indices src+2*s.indices 128310≤s.indices dst)
    (pos : 0<NLAVectorSquaredSumProgram.value (s.indices 128310) 1 (s.indices src) s.memory) :
    ∃ t f,execute (kernel src dst reg) t s=some f ∧ Halted (kernel src dst reg) f ∧
      t≤8+NLAVectorNormalizationProgram.clock (s.indices 128310) ∧
      0<f.registers reg ∧
      (∀ i : Fin (s.indices 128310),NLAPolynomialDegree.readComplex f.memory (s.indices dst) i.val=
        NLAPolynomialDegree.readComplex s.memory (s.indices src) i.val/(f.registers reg:ℂ)) ∧
      ((8/9:ℝ)≤‖vector (s.indices 128310) 1 (s.indices dst) f.memory‖ ∧
        ‖vector (s.indices 128310) 1 (s.indices dst) f.memory‖≤1) ∧
      (∀ i,90000 ≤ i → f.indices i=s.indices i) ∧
      (∀ i,79 ≤ i → i≠reg → f.registers i=s.registers i) ∧
      ∀ i, i < s.indices dst ∨ s.indices dst+2*s.indices 128310 ≤ i → f.memory i=s.memory i := by
  let b:=run (args src dst) s
  let c:={b with pc:=0}
  have m : c.memory=s.memory:=run_memory _ _
  have rs : c.registers=s.registers:=run_reals _ _
  have ind (i : ℕ) (hi : 90000 ≤ i) : c.indices i=s.indices i:=by
    apply run_index_outside (args src dst) s i
    intro v hv
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega
  have setup:=program_correct (args src dst) s pc
  obtain ⟨n0,src0,stride,dst0⟩:=args_ready src dst s hs hd
  let n:=s.indices 128310
  obtain ⟨t,x,ex,hx,_,ct,res⟩:=NLAVectorNormalizationRoot.normalizationProgram_correct n
    (s.indices src) 1 (s.indices dst) c rfl n0 src0 stride dst0 (by decide)
    (Or.inr (by simpa using hn)) (m ▸ pos)
  let prepCode:=sequenceProgram (program (args src dst)) NLAVectorNormalizationProgram.normalizationProgram
  let after:=relocateState (program (args src dst)).length x
  have ex1 : execute prepCode (5+1+t) s=some after:=execute_sequence _ _ _ _ _ _ _ setup.1 setup.2.1 ex
  have hp1 : Halted prepCode after:=halted_sequence _ _ _ hx
  obtain ⟨ex2,h2⟩:=save_exec reg {after with pc:=0} rfl
  have ws:=res.norm_window
  rw [value_norm,Real.sqrt_sq (norm_nonneg _)] at ws
  let endstate:=relocateState prepCode.length (saved reg {after with pc:=0})
  have scale : endstate.registers reg=x.registers 70*x.registers 78:=Function.update_self ..
  refine ⟨_,endstate,execute_sequence _ _ _ _ _ _ _ ex1 hp1 ex2,halted_sequence _ _ _ h2,
    by change _≤8+NLAVectorNormalizationProgram.clock n;omega,scale ▸ res.scale_positive,?_,ws,?_,?_,?_⟩
  · intro i
    rw [scale]
    change NLAPolynomialDegree.readComplex x.memory _ _= _
    simpa only [one_mul,m] using res.words i.val i.isLt
  · intro i hi
    exact (res.indices i (by omega)).trans (ind i hi)
  · intro i hi ne
    change Function.update x.registers reg _ i=s.registers i
    rw [Function.update_of_ne ne]
    exact (res.reals i hi).trans (congrFun rs i)
  · intro i hi
    exact (res.memory i hi).trans (congrFun m i)

end NLARootIndividualCoordinateCall
end
