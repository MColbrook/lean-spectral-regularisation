module

public import SpectralRegularisation.Implementation.RootBatchPackedSignQueryWork

@[expose] public section

/-! A fixed guarded caller for scans whose body owns its counters. Both
the return jump and each guard instruction contribute to the bound. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed.Scan
open DeterministicSpectralRegularisation

def finish (body : Program) := 1+body.length
def header (x y : ℕ) (body : Program) : Program := [.indexBranchLT x y 1 (finish body)]
def code (x y : ℕ) (body : Program) := embedProgram (header x y body) body [.halt] (.indexBranchLT 0 0 0 0)

theorem stopped (x y : ℕ) (body : Program) (s : MachineState) : Halted (code x y body) {s with pc:=finish body} := by
  let front:=header x y body
  have length : (front++body.map (relocateInstruction front.length (.indexBranchLT 0 0 0 0))).length=finish body:=by
    simp [front,header,finish];omega
  have h:=instruction_at_prefix (front++body.map (relocateInstruction front.length (.indexBranchLT 0 0 0 0))) [] .halt
  rw [length] at h
  simpa only [Halted,code,embedProgram,front,List.append_assoc] using h

theorem once {x y : ℕ} {body : Program} {s f : MachineState} {t : ℕ} (go : s.indices x<s.indices y)
    (ex : execute body t {s with pc:=0}=some f) (stop : Halted body f) :
    execute (code x y body) (1+t+1) {s with pc:=0}=some {f with pc:=0} := by
  have start : execute (code x y body) 1 {s with pc:=0}=some {s with pc:=1}:=by
    simp [execute,step,code,header,embedProgram,go]
  have e:=embedProgram_execute (header x y body) body [.halt] (.indexBranchLT 0 0 0 0) t {s with pc:=0} f ex
  have h:=embedProgram_halt_target (header x y body) body [.halt] (.indexBranchLT 0 0 0 0) f stop
  change execute (code x y body) t {s with pc:=1}=some (relocateState 1 f) at e
  change (code x y body)[1+f.pc]?=some (.indexBranchLT 0 0 0 0) at h
  rw [execute_add,execute_add,start,Option.bind_some,e,Option.bind_some]
  simp [execute,step,relocateState,h]

theorem loop {x y C : ℕ} {body : Program} (inv : ℕ→MachineState→Prop)
    (off : ∀ s,inv 0 s → ¬s.indices x<s.indices y)
    (advance : ∀ j s,inv (j+1) s → s.indices x<s.indices y ∧
      ∃ t f,execute body t {s with pc:=0}=some f ∧ Halted body f ∧ t≤C ∧ inv j f)
    (rem : ℕ) (s : MachineState) (atStart : inv rem s) :
    ∃ t f,execute (code x y body) t {s with pc:=0}=some {f with pc:=finish body} ∧
      Halted (code x y body) {f with pc:=finish body} ∧ t≤rem*(C+2)+1 ∧ inv 0 f := by
  induction rem generalizing s with
  | zero =>
    have last:=off s atStart
    refine ⟨1,s,?_,stopped _ _ _ _,by omega,atStart⟩
    simp [execute,step,code,header,embedProgram,last]
  | succ rem ih =>
    obtain ⟨g,t,f,ex,halt,c,next⟩:=advance rem s atStart
    have begin:=once g ex halt
    obtain ⟨u,last,endRun,done,cu,res⟩:=ih f next
    refine ⟨1+t+1+u,last,?_,done,?_,res⟩
    · rw [execute_add,begin,Option.bind_some];exact endRun
    · rw [Nat.succ_mul];omega

end NLARootBatch.Packed.Scan
end
