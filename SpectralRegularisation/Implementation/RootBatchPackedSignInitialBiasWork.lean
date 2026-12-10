module

public import SpectralRegularisation.Implementation.RootBatchPackedSignPrepareColumnWork

@[expose] public section

/-! Initialise each row bias with n H² from the actual row and field
counts, including the empty-group case. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed.Prepare
open DeterministicSpectralRegularisation

def initBias : Program := [.indexLiteral 131061 0 1,.indexLiteral 131062 1 2,
 .mul 131061 131042 131042 3,.indexToReal 131062 131041 4,.mul 131061 131062 131061 5,
 .indexBranchLT 131061 131040 6 9,.indexAdd 131063 131043 131061 7,.write 131063 131061 8,
 .indexAdd 131061 131061 131062 5,.halt]
def initialBias (a : MachineState) := (a.indices 131041:ℝ)*(a.registers 131042)^2
def fillReady (a : MachineState) : MachineState :=
  {a with
    pc := 5
    indices := Function.update (Function.update a.indices 131061 0) 131062 1
    registers := Function.update (Function.update (Function.update a.registers 131061 (a.registers 131042*a.registers 131042))
      131062 (a.indices 131041:ℝ)) 131061 (initialBias a)}
def fillNext (s : MachineState) : MachineState :=
  let loc:=s.indices 131043+s.indices 131061
  {s with
    pc := 5
    indices := Function.update (Function.update s.indices 131063 loc) 131061 (s.indices 131061+s.indices 131062)
    memory := Function.update s.memory loc (s.registers 131061)}

structure Fill (a s : MachineState) (j : ℕ) : Prop where
  pc : s.pc=5
  pos : s.indices 131061=j
  one : s.indices 131062=1
  val : s.registers 131061=initialBias a
  ix : ∀ i,(i<131061 ∨ 131064 ≤ i) → s.indices i=a.indices i
  reg : ∀ i,(i<131061 ∨ 131063 ≤ i) → s.registers i=a.registers i
  ready : ∀ i<j,s.memory (a.indices 131043+i)=initialBias a
  before : ∀ x,(x<a.indices 131043 ∨ a.indices 131043+j≤x) → s.memory x=a.memory x

theorem fill_start (a : MachineState) (pc : a.pc=0) :
    execute initBias 5 a=some (fillReady a) ∧ Fill a (fillReady a) 0 := by
  constructor
  · simp [execute,step,initBias,pc,fillReady,initialBias,pow_two]
  · refine ⟨rfl,?_,?_,?_,?_,?_,?_,fun _ _=>rfl⟩
    · simp [fillReady]
    · simp [fillReady]
    · simp [fillReady]
    · intro i hi;simp [fillReady,show i≠131061 by omega,show i≠131062 by omega]
    · intro i hi;simp [fillReady,show i≠131061 by omega,show i≠131062 by omega]
    · intro i hi;omega

theorem fill_step {a s : MachineState} {j : ℕ} (h : Fill a s j) (hj : j<a.indices 131040) :
    execute initBias 4 s=some (fillNext s) ∧ Fill a (fillNext s) (j+1) := by
  have g : s.indices 131061<s.indices 131040:=by rw [h.pos,h.ix 131040 (by decide)];exact hj
  constructor
  · simp [execute,step,initBias,h.pc,g,fillNext]
  · have loc : s.indices 131043+s.indices 131061=a.indices 131043+j:=by rw [h.pos,h.ix 131043 (by decide)]
    refine ⟨rfl,?_,?_,h.val,?_,h.reg,?_,?_⟩
    · simp [fillNext,h.pos,h.one]
    · simp [fillNext,h.one]
    · intro i hi;simp [fillNext,show i≠131061 by omega,show i≠131063 by omega,h.ix i hi]
    · intro i hi
      simp only [fillNext,loc,h.val]
      by_cases last : i=j
      · subst i;simp
      · rw [Function.update_of_ne (show a.indices 131043+i≠a.indices 131043+j by omega)]
        exact h.ready i (by omega)
    · intro x hx
      simp only [fillNext,loc,h.val]
      rw [Function.update_of_ne (show x≠a.indices 131043+j by omega)]
      exact h.before x (by omega)

theorem fill_loop (a : MachineState) (left j : ℕ) (s : MachineState) (h : Fill a s j)
    (len : j+left=a.indices 131040) :
    ∃ f,execute initBias (4*left+1) s=some f ∧ Halted initBias f ∧ Fill a {f with pc:=5} (a.indices 131040) := by
  induction left generalizing j s with
  | zero =>
    have eq : j=a.indices 131040:=by omega
    refine ⟨{s with pc:=9},?_,rfl,?_⟩
    · simp [execute,step,initBias,h.pc,h.pos,h.ix 131040 (by decide),eq]
    · rw [←eq];exact {h with pc:=rfl}
  | succ rem ih =>
    obtain ⟨one,next⟩:=fill_step h (by omega)
    obtain ⟨f,ex,halt,res⟩:=ih (j+1) (fillNext s) next (by omega)
    refine ⟨f,?_,halt,res⟩
    have e:=NLAScalarTrialSelector.execute_trans initBias 4 (4*rem+1) _ _ _ one ex
    simpa only [show 4+(4*rem+1)=4*(rem+1)+1 by omega] using e

theorem fill_correct (a : MachineState) (pc : a.pc=0) :
    ∃ f,execute initBias (4*a.indices 131040+6) a=some f ∧ Halted initBias f ∧
      (∀ i<a.indices 131040,f.memory (a.indices 131043+i)=initialBias a) ∧
      (∀ x,(x<a.indices 131043 ∨ a.indices 131043+a.indices 131040≤x) → f.memory x=a.memory x) ∧
      (∀ i,(i<131061 ∨ 131064 ≤ i) → f.indices i=a.indices i) ∧
      (∀ i,(i<131061 ∨ 131063 ≤ i) → f.registers i=a.registers i) := by
  obtain ⟨run,first⟩:=fill_start a pc
  obtain ⟨f,ex,stop,res⟩:=fill_loop a (a.indices 131040) 0 (fillReady a) first (by omega)
  refine ⟨f,?_,stop,res.ready,res.before,res.ix,res.reg⟩
  have e:=NLAScalarTrialSelector.execute_trans initBias 5 (4*a.indices 131040+1) _ _ _ run ex
  simpa only [show 5+(4*a.indices 131040+1)=4*a.indices 131040+6 by omega] using e

end NLARootBatch.Packed.Prepare
end
