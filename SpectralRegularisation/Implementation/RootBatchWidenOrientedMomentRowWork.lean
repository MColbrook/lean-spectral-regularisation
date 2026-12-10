module

public import SpectralRegularisation.Implementation.RootBatchHeadWidenSingleRowWork
public import SpectralRegularisation.Implementation.RootBatchWidenRowPrefixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.MomentEmbed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
def rowSource (mode:RowKind) (a:MachineState):ℕ:=a.indices (originalPort mode)+2*inputOffset mode (a.indices 187500) (a.indices 187516) (a.indices 187517)
def rowOutput (mode:RowKind) (a:MachineState):ℕ:=a.indices (expandedPort mode)+2*outputOffset mode (a.indices 187500) (a.indices 187516) (a.indices 187517)
def physicalRow (mode:RowKind):Program:=sequenceProgram (program (rowRoute mode)) (sequenceProgram (rowHeader mode) widenOneRow)
structure RowWritten (mode:RowKind) (a f:MachineState):Prop where
  header:NLAPolynomialDegree.readComplex f.memory (rowOutput mode a) 0=((headerValue mode (a.memory (a.indices 187512+a.indices 187516)):ℝ):ℂ)
  tail:∀ j,j<a.indices 187500 → NLAPolynomialDegree.readComplex f.memory (rowOutput mode a) (j+1)=
    if j<copyCount mode (a.indices 187500) then NLAPolynomialDegree.readComplex a.memory (rowSource mode a) j else 0
  frame:∀ x,x<rowOutput mode a ∨ rowOutput mode a+2*(a.indices 187500+1)≤x → f.memory x=a.memory x
  high:∀ k,34≤k → k∉[187501,187502,187503,187505,187506] → f.indices k=a.indices k
  reals:∀ k,5<k → k≠187504 → f.registers k=a.registers k
theorem physical_moment_row (mode:RowKind) (a:MachineState) (pc:a.pc=0)
    (sep:copyCount mode (a.indices 187500)=0 ∨ rowSource mode a+2*copyCount mode (a.indices 187500)≤rowOutput mode a):
    ∃ t f,execute (physicalRow mode) t a=some f ∧ Halted (physicalRow mode) f ∧ t≤19*(a.indices 187500)+60 ∧ RowWritten mode a f:=by
  obtain ⟨u,b,prep,hh,rate,mem,rg,src,dst,wid,srcH,ix⟩:=route_widened_row mode a pc
  let c:={b with pc:=0}
  obtain ⟨g,read,hg,ni,mh,head,re⟩:=row_header mode c rfl
  let h:={g with pc:=0}
  have high(k:ℕ)(lo:12<k)(skip:k∉[187501,187502,187503,187506]):h.indices k=a.indices k:=
    (congrFun ni k).trans (ix k lo skip)
  have hm:h.memory=a.memory:=mh.trans mem
  have H:h.registers 187504=headerValue mode (a.memory (a.indices 187512+a.indices 187516)):=by
    change g.registers 187504=_;rw [head];change headerValue mode (b.memory (b.indices 187506))=_;rw [mem,srcH]
  obtain ⟨v,f,go,hf,price,one,tail,frame,idx,real⟩:=widen_one_row h rfl (a.indices 187500) (copyCount mode (a.indices 187500)) (rowSource mode a) (rowOutput mode a)
    (high _ (by decide) (by decide)) ((congrFun ni _).trans wid) ((congrFun ni _).trans src) ((congrFun ni _).trans dst)
    (by cases mode <;> simp [copyCount]) sep
  rw [H] at one
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prep hh (execute_sequence _ _ _ _ _ _ _ read hg go),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),by omega,⟨one,?_,?_,?_,?_⟩⟩
  · intro j bounds;rw [←hm];exact tail j bounds
  · intro x hx;exact (frame x hx).trans (congrFun hm x)
  · intro k lo skip;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at skip
    exact (idx k lo (by omega)).trans (high k (by omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega))
  · intro k lo skip;exact (real k lo).trans ((re k skip).trans (congrFun rg k))
end NLARootBatch.MomentEmbed
end
