module

public import SpectralRegularisation.Implementation.RootBatchAcceptedLogFrameWork
public import SpectralRegularisation.Implementation.RootBatchPaidRegisterListWork
public import SpectralRegularisation.Implementation.RootBatchActualLoggedReferenceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLARootBatch.Log NLARootBatch.LaneGuard NLARootLocalStagePotential
open NLAFFTClientReferenceCauchyPencilCharpolyValues
def continuingPorts:List ℕ:=[31,90000,91010,106180,107700,107710,114003,114352,118000,120001,120002,120003,120004,
  130800,130801,130803,130804,131141,131160,131161,131162,131163,131164,131165,131202,178110,178111,178240,178241,
  179060,179061,180000,180012,180013,183030,183031,183040,183041,183049,185150,185151,186203,186230,186231,187300,187301,187302,187303]
def continuingGuard (body:Program)(extra:List ℕ):Program:=protect body (continuingPorts++extra)
structure PreservedContinuation (extra:List ℕ)(a f:MachineState):Prop where
  indices:∀i,i∈continuingPorts++extra → f.indices i=a.indices i
  reals:∀i,i∈continuingPorts++extra → f.registers i=a.registers i
theorem continuing_guard {body:Program}{a b:MachineState}{t:ℕ} (pc:a.pc=0)(ex:execute body t a=some b)(halt:Halted body b)
    (extra:List ℕ)(bounds:∀i∈extra,i<220000)(rankFree:130802∉extra):
    ∃f,execute (continuingGuard body extra) (t+7*(continuingPorts.length+extra.length)) a=some f ∧
      Halted (continuingGuard body extra) f ∧ f.memory=b.memory ∧ f.indices 130802=b.indices 130802 ∧ PreservedContinuation extra a f:=by
  have reset:({a with pc:=0}:MachineState)=a:=by cases a;simpa using pc.symm
  have small(i:ℕ)(hi:i∈continuingPorts++extra):i<220000:=by
    rcases List.mem_append.mp hi with hh|hh
    · simp only [continuingPorts,List.mem_cons,List.not_mem_nil,or_false] at hh
      omega
    · exact bounds i hh
  obtain ⟨f,trace,hf,mem,ix,reg⟩:=protect_many (s:=a) (by rwa [reset]) halt _ small
  rw [reset,List.length_append] at trace
  have no:130802∉continuingPorts++extra:=by simpa only [List.mem_append,not_or] using And.intro (show 130802∉continuingPorts by decide) rankFree
  exact ⟨f,trace,hf,mem,by simpa only [if_neg no] using ix 130802 (by decide),
    ⟨fun i hi=>by simpa only [if_pos hi] using ix i (small i hi),fun i hi=>by simpa only [if_pos hi] using reg i (small i hi)⟩⟩
structure BasesBeforeLog (n bank:ℕ)(s:MachineState):Prop where
  right:s.indices 120002+2*n*n≤bank
  left:s.indices 120003+2*n*n≤bank
  nodes:s.indices 131141+2*n≤bank
theorem LoggedReference.next_from_packet {p:Parameters}{k bank:ℕ}{X W:CMatrix p.n}{v:Fin p.n→ℂ}{a f:MachineState}{extra:List ℕ}
    (old:LoggedReference p k bank X W v a)(below:BasesBeforeLog p.n bank a)
    (room:recordBase p.n bank (k+2)≤a.indices 31)(rank:f.indices 130802=k+1)(regs:PreservedContinuation extra a f)
    (mem:LogOutside p.n (recordBase p.n (recordBase p.n bank 1) k) (a.indices 31) a f):
    LoggedReference p (k+1) bank X W v f ∧ BasesBeforeLog p.n bank f:=by
  have port (i:ℕ)(hi:i∈continuingPorts):f.indices i=a.indices i:=regs.indices _ (List.mem_append.mpr (Or.inl hi))
  have pre:∀x,x<bank → f.memory x=a.memory x:=by
    intro x hx
    have first:bank≤recordBase p.n (recordBase p.n bank 1) k:=by unfold recordBase;omega
    have top:bank≤a.indices 31:=by unfold recordBase at room;omega
    exact mem x (hx.trans_le top) (Or.inl (hx.trans_le first))
  have blank:=port 31 (by decide)
  have Px:=port 120002 (by decide)
  have Pw:=port 120003 (by decide)
  have Pn:=port 131141 (by decide)
  refine ⟨⟨(port _ (by decide)).trans old.dim,(port _ (by decide)).trans old.n0,rank,(port _ (by decide)).trans old.records,
    (port _ (by decide)).trans old.precision,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · rw [blank];exact room
  · rw [Pn,blank];exact old.nodeLive
  · rw [port 130803 (by decide),blank];exact old.xLive
  · rw [port 130804 (by decide),blank];exact old.yLive
  · rw [Px,blank];exact old.XLive
  · rw [Pw,blank];exact old.WLive
  · rw [Px];exact (square_before below.right pre).trans old.xview
  · rw [Pw];exact (square_before below.left pre).trans old.wview
  · rw [Pn];exact (nodes_before below.nodes pre).trans old.nodes
  · rw [port 120004 (by decide),Pn];exact old.original
  · rw [Px];exact below.right
  · rw [Pw];exact below.left
  · rw [Pn];exact below.nodes
end NLARootBatch.Log.Pack
end
