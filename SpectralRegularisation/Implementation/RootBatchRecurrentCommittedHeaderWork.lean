module

public import SpectralRegularisation.Implementation.RootBatchContinuingLogHeaderWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLARootBatch.Log NLARootLocalStagePotential
open NLAFFTClientReferenceCauchyPencilCharpolyValues
theorem LogOutside.starter {n bank k:ℕ}{a f:MachineState}
    (live:recordBase n bank (k+2)≤a.indices 31)
    (patch:LogOutside n (recordBase n (recordBase n bank 1) k) (a.indices 31) a f):
    storedTerm n bank f.memory=storedTerm n bank a.memory:=by
  let slot:=recordBase n (recordBase n bank 1) k
  have low:bank+(6*n+2)≤slot:=by unfold slot recordBase;omega
  have high:slot≤a.indices 31:=by
    unfold slot recordBase at *
    have eq:(6*n+2)*(k+2)=(6*n+2)+(6*n+2)*k+(6*n+2):=by ring
    omega
  exact stored_before low (fun x hx=>patch x (hx.trans_le high) (Or.inl hx))
theorem reset_committed_header {p:Parameters}{k bank:ℕ}{X W:CMatrix p.n}{v:Fin p.n→ℂ}{a b:MachineState}{program:Program}{t:ℕ}
    (pc:a.pc=0)(go:execute program t a=some b)(halt:Halted program b)(rank:b.indices 130802=k+1)
    (view:LoggedReference p k bank X W v a)(below:BasesBeforeLog p.n bank a)
    (room:recordBase p.n bank (k+2)≤a.indices 31)
    (patch:LogOutside p.n (recordBase p.n (recordBase p.n bank 1) k) (a.indices 31) a b)
    (extra:List ℕ)(bounded:∀i∈extra,i<220000)(count:130802∉extra):
    ∃ f,execute (continuingGuard program extra) (t+7*(continuingPorts.length+extra.length)) a=some f ∧
      Halted (continuingGuard program extra) f ∧ f.memory=b.memory ∧ f.indices 130802=k+1 ∧
      f.indices 31=a.indices 31 ∧ PreservedContinuation extra a f ∧ LoggedReference p (k+1) bank X W v f ∧
      BasesBeforeLog p.n bank f ∧ LogOutside p.n (recordBase p.n (recordBase p.n bank 1) k) (a.indices 31) a f ∧
      logMatrix X W v (k+1) bank f.memory=currentMatrix (X*(diagonal v+coord (storedTerm p.n bank a.memory))*W) X W
        (recordBase p.n bank 1) (k+1) b.memory:=by
  obtain ⟨f,ex,hf,mem,rk,ctrl⟩:=continuing_guard pc go halt extra bounded count
  have kept:LogOutside p.n (recordBase p.n (recordBase p.n bank 1) k) (a.indices 31) a f:=by
    intro x hx hs;rw [mem];exact patch x hx hs
  have next:=view.next_from_packet below room (rk.trans rank) ctrl kept
  refine ⟨f,ex,hf,mem,rk.trans rank,ctrl.indices 31 (List.mem_append.mpr (Or.inl (by decide))),ctrl,next.1,next.2,kept,?_⟩
  unfold logMatrix
  rw [LogOutside.starter room kept,mem]
end NLARootBatch.Log.Pack
end
