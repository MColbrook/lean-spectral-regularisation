module

public import SpectralRegularisation.Implementation.RootBatchPencilRecordBankWork
public import SpectralRegularisation.Implementation.RootGeneralGeneratorTransposeWork

@[expose] public section

/-! Copy the weights or either coordinate-vector panel out of the
actual record bank using the checked strided rectangular copier. Only
the requested output rectangle may change. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Log
  NLAStridedRowCopyProgram NLAStridedRowCopyExecution

inductive Panel where | weight | left | right deriving DecidableEq
def sz (part : Panel) (n : ℕ) := match part with | .weight => 1 | _ => n
def offset (part : Panel) (n : ℕ) := match part with | .weight => 0 | .left => 2+2*n | .right => 2
def dest (part : Panel) := match part with | .weight => 131203 | .left => 131205 | .right => 131206

def args (part : Panel) : List Assignment := [
  .literal 131210 0,.literal 131211 1,.literal 131212 2,.literal 131213 3,
  .add 0 131201 131210,.mul 2 131213 131200,.add 2 2 131211,
  .mul 131214 131212 131200,.add 131215 131212 131214,
  .add 1 (if part=.weight then 131211 else 131200) 131210,.add 3 1 131210,
  .add 15 131202 (match part with | .weight => 131210 | .left => 131215 | .right => 131212),
  .add 16 (dest part) 131210]
def panelCode (part : Panel) := sequenceProgram (program (args part)) rowCopyProgram
def n (s : MachineState) := s.indices 131200
def h (s : MachineState) := s.indices 131201
def base (s : MachineState) := s.indices 131202
def addr (part : Panel) (s : MachineState) := s.indices (dest part)

theorem panel_execute (part : Panel) (s : MachineState) (pc : s.pc=0)
    (apart : base s+offset part (n s)+h s*(2*(3*n s+1))≤addr part s) :
    ∃ t f,execute (panelCode part) t s=some f ∧ Halted (panelCode part) f ∧
      t≤h s*(12*sz part (n s)+16)+39 ∧
      (∀ i : Fin (h s),∀ j : Fin (sz part (n s)),NLAPolynomialDegree.readComplex f.memory (addr part s) (i.val*sz part (n s)+j.val)=
        NLAPolynomialDegree.readComplex s.memory (base s+offset part (n s)) (i.val*(3*n s+1)+j.val)) ∧
      (∀ z,(z<addr part s ∨ addr part s+h s*(2*sz part (n s))≤z)→f.memory z=s.memory z) ∧
      (∀ i,13300 ≤ i → (i<131210 ∨ 131215 < i) → f.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → f.registers i=s.registers i) := by
  let m:=run (args part) s
  let a:={m with pc:=0}
  have idx:=program_correct (args part) s pc
  have mem : a.memory=s.memory:=run_memory (args part) s
  have re : a.registers=s.registers:=run_reals (args part) s
  have keys : a.indices 0=h s ∧ a.indices 1=sz part (n s) ∧ a.indices 2=3*n s+1 ∧
      a.indices 3=sz part (n s) ∧ a.indices 15=base s+offset part (n s) ∧ a.indices 16=addr part s:=by
    cases part <;> simp [a,m,args,run,applyAssignment,destination,value,Function.update,sz,offset,n,h,base,addr,dest]
  obtain ⟨kh,kn,ks,kd,kp,ka⟩:=keys
  have small : sz part (n s)≤3*n s+1:=by cases part <;> simp [sz] <;> omega
  obtain ⟨t,g,ex,hg,_,ct,words,_,_,_,_,fr,ix,reg⟩:=rowCopyProgram_correct (h s) (sz part (n s)) (3*n s+1) (sz part (n s))
    (base s+offset part (n s)) (addr part s) a rfl kh kn ks kd kp ka small le_rfl (Or.inl apart)
  have keep (i : ℕ) (hi : 13300 ≤ i) (cl : i<131210 ∨ 131215 < i) : a.indices i=s.indices i:=by
    change (run (args part) s).indices i=s.indices i
    apply run_index_outside;intro w hw
    have ne : i∉(args part).map destination:=by simp [args,destination];omega
    exact fun eq=>ne (List.mem_map.mpr ⟨w,hw,eq.symm⟩)
  have all:=execute_sequence (program (args part)) rowCopyProgram s m g 13 t idx.1 idx.2.1 ex
  refine ⟨_,_,all,halted_sequence _ _ _ hg,by omega,?_,?_,fun i hi cl=>(ix i hi).trans (keep i hi cl),
    fun i hi=>(reg i hi).trans (congrFun re i)⟩
  · intro i j
    have e:=copied_complex words i j
    rwa [mem] at e
  · intro z hz;exact (fr z hz).trans (congrFun mem z)

end NLARootBatch.Log.Pack
end
