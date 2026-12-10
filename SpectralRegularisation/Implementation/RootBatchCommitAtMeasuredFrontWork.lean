module

public import SpectralRegularisation.Implementation.RootBatchRecurrentCommittedHeaderWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootLocalStagePotential NLARootBatch.Log
open NLAFFTClientReferenceCauchyPencilCharpolyValues
def rewindMeasured:Program:=[.indexLiteral 194025 0 1,.indexAdd 31 184207 194025 2,.halt]
def afterRewind (s:MachineState):MachineState:=
  {s with pc:=2,indices:=Function.update (Function.update s.indices 194025 0) 31 (s.indices 184207)}
theorem rewind_measured_front (s:MachineState):
    execute rewindMeasured 2 {s with pc:=0}=some (afterRewind s) ∧ Halted rewindMeasured (afterRewind s):=by
  simp [execute,step,Halted,rewindMeasured,afterRewind,Function.update_apply]
def commitMeasured (body:Program)(extra:List ℕ):Program:=
  sequenceProgram (continuingGuard body (184207::extra)) rewindMeasured
theorem commit_from_measured_words {p:Parameters}{k bank:ℕ}{X W:CMatrix p.n}{v:Fin p.n→ℂ}{a s b:MachineState}
    {body:Program}{t:ℕ}(run:execute body t {s with pc:=0}=some b)(done:Halted body b)(rk:b.indices 130802=k+1)
    (view:LoggedReference p k bank X W v a)(below:BasesBeforeLog p.n bank a)(room:recordBase p.n bank (k+2)≤a.indices 31)
    (patch:LogOutside p.n (recordBase p.n (recordBase p.n bank 1) k) (a.indices 31) a b)
    (right:s.indices 184207=a.indices 31)(extra:List ℕ)(bounded:∀i∈extra,i<220000)(no:130802∉extra)(scratch:194025∉extra)
    (saved:∀i∈continuingPorts++extra,i≠31 → s.indices i=a.indices i ∧ s.registers i=a.registers i):
    ∃f,execute (commitMeasured body extra) (t+7*(continuingPorts.length+(184207::extra).length)+1+2) {s with pc:=0}=some f ∧
      Halted (commitMeasured body extra) f ∧ f.memory=b.memory ∧ f.indices 130802=k+1 ∧ f.indices 31=a.indices 31 ∧
      (∀i∈continuingPorts++extra,f.indices i=a.indices i) ∧ (∀i∈continuingPorts++extra,i≠31 → f.registers i=a.registers i) ∧
      LoggedReference p (k+1) bank X W v f ∧ BasesBeforeLog p.n bank f ∧
      LogOutside p.n (recordBase p.n (recordBase p.n bank 1) k) (a.indices 31) a f ∧
      logMatrix X W v (k+1) bank f.memory=currentMatrix (X*(Matrix.diagonal v+coord (storedTerm p.n bank a.memory))*W) X W
        (recordBase p.n bank 1) (k+1) b.memory:=by
  have small(i:ℕ)(hi:i∈184207::extra):i<220000:=by
    rcases List.mem_cons.mp hi with eq|hs
    · omega
    · exact bounded i hs
  have nor:130802∉184207::extra:=by simpa using no
  obtain ⟨g,eg,hg,mg,ng,ctrl⟩:=continuing_guard (a:={s with pc:=0}) rfl run done (184207::extra) small nor
  obtain ⟨er,hr⟩:=rewind_measured_front g
  let f:=relocateState (continuingGuard body (184207::extra)).length (afterRewind g)
  have transit(i:ℕ)(hi:i∈continuingPorts++extra):i∈continuingPorts++(184207::extra):=by
    simp only [List.mem_append,List.mem_cons] at *;tauto
  have nonscratch(i:ℕ)(hi:i∈continuingPorts++extra):i≠194025:=by
    rintro rfl
    rcases List.mem_append.mp hi with h|h
    · exact (show 194025∉continuingPorts by decide) h
    · exact scratch h
  have frontier:f.indices 31=a.indices 31:=by
    change (Function.update (Function.update g.indices 194025 0) 31 (g.indices 184207)) 31=_
    rw [Function.update_self]
    exact (ctrl.indices 184207 (by simp)).trans right
  have ix(i:ℕ)(hi:i∈continuingPorts++extra):f.indices i=a.indices i:=by
    by_cases eq:i=31
    · subst i;exact frontier
    · have h:=ctrl.indices i (transit i hi)
      simpa only [f,relocateState,afterRewind,Function.update_of_ne eq,Function.update_of_ne (nonscratch i hi)] using h.trans (saved i hi eq).1
  have re(i:ℕ)(hi:i∈continuingPorts++extra)(neq:i≠31):f.registers i=a.registers i:=(ctrl.reals i (transit i hi)).trans (saved i hi neq).2
  have rank:f.indices 130802=k+1:=by simpa [f,relocateState,afterRewind,Function.update_of_ne] using ng.trans rk
  have kept:LogOutside p.n (recordBase p.n (recordBase p.n bank 1) k) (a.indices 31) a f:=by
    intro x hx hs;change g.memory x=a.memory x;rw [mg];exact patch x hx hs
  let origin:MachineState:={a with registers:=f.registers}
  have old:LoggedReference p k bank X W v origin:=⟨view.dim,view.n0,view.count,view.records,view.precision,view.logLive,view.nodeLive,view.xLive,
    view.yLive,view.XLive,view.WLive,view.xview,view.wview,view.nodes,view.original⟩
  have base:BasesBeforeLog p.n bank origin:=⟨below.right,below.left,below.nodes⟩
  have caps:PreservedContinuation extra origin f:=⟨ix,fun _ _=>rfl⟩
  have next:=old.next_from_packet base room rank caps kept
  refine ⟨f,execute_sequence _ _ _ _ _ _ _ eg hg er,halted_sequence _ _ _ hr,mg,rank,frontier,ix,re,next.1,next.2,kept,?_⟩
  unfold logMatrix
  rw [LogOutside.starter room kept]
  change _=_
  simpa only [f,relocateState,afterRewind,mg]
end NLARootBatch.Log.Pack
end
