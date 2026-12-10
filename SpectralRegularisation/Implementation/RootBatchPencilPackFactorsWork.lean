module

public import SpectralRegularisation.Implementation.RootBatchPencilPackCallsWork

@[expose] public section

/-! The three factor arrays consumed by the characteristic-pair producer
are written by one ordinary execution from a contiguous record bank. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
  NLAFFTClientReferenceCauchyPencilCharpolyValues

theorem PackStep.chain {p q : Program} {c d lo hi t u : ℕ} {s f g : MachineState}
    (e : PackStep p c lo s f t) (v : PackStep q d hi {f with pc:=0} g u) (small : lo≤hi) :
    PackStep (sequenceProgram p q) (c+1+d) lo s (relocateState p.length g) (t+1+u) :=
  ⟨execute_sequence _ _ _ _ _ _ _ e.execute e.halt v.execute,halted_sequence _ _ _ v.halt,
   by have:=e.cost;have:=v.cost;omega,fun i lt=>(v.liveMemory i (lt.trans_le small)).trans (e.liveMemory i lt),
   fun i k l=>(v.nat i k l).trans (e.nat i k l),fun i k=>(v.real i k).trans (e.real i k)⟩

def factorsCode := sequenceProgram (panelCode .weight) (sequenceProgram diagCode
  (sequenceProgram (panelCode .left) (sequenceProgram (panelCode .right) transposeCode)))
def factorsClock (a : Arena) := (a.H*(12*1+16)+39)+1+((1000*(a.H+1)^2+5)+1+
  ((a.H*(12*a.N+16)+39)+1+((a.H*(12*a.N+16)+39)+1+(6+NLAOrdinaryRectangularTransposeProgram.transposeClock a.H a.N))))

theorem factors_execute (a : Arena) (s : MachineState) (pc : s.pc=0) (ps : a.Ports s) :
    ∃ t f,PackStep factorsCode (factorsClock a) a.T s f t ∧
      smallMatrix a.H a.K f.memory=Matrix.diagonal (fun i : Fin a.H=>(storedTerm a.N (recordBase a.N a.B i.val) s.memory).t) ∧
      leftMatrix a.N a.H a.L f.memory=(fun i j=>(storedTerm a.N (recordBase a.N a.B i.val) s.memory).b j) ∧
      rightMatrix a.N a.H a.R f.memory=(fun i j=>(storedTerm a.N (recordBase a.N a.B j.val) s.memory).a i) := by
  obtain ⟨t1,f1,e1,w⟩:=a.weights s pc ps
  let s1:={f1 with pc:=0}
  obtain ⟨t2,f2,e2,k⟩:=a.diag s1 rfl (e1.ports ps)
  let s2:={f2 with pc:=0}
  obtain ⟨t3,f3,e3,l⟩:=a.lefts s2 rfl (e2.ports (e1.ports ps))
  let s3:={f3 with pc:=0}
  obtain ⟨t4,f4,e4,r⟩:=a.rights s3 rfl (e3.ports (e2.ports (e1.ports ps)))
  let s4:={f4 with pc:=0}
  obtain ⟨t5,f5,e5,tr⟩:=a.transposed s4 rfl (e4.ports (e3.ports (e2.ports (e1.ports ps))))
  have e45:=e4.chain e5 a.v_le_r
  have e345:=e3.chain e45 a.l_le_v
  have e2345:=e2.chain e345 a.k_le_l
  have ex:=e1.chain e2345 a.t_le_k
  have pref2 (x : ℕ) (hx : x<a.T) : s2.memory x=s.memory x:=
    (e2.liveMemory x (hx.trans_le a.t_le_k)).trans (e1.liveMemory x hx)
  have pref3 (x : ℕ) (hx : x<a.T) : s3.memory x=s.memory x:=
    (e3.liveMemory x (hx.trans_le (a.t_le_k.trans a.k_le_l))).trans (pref2 x hx)
  have kPrefix (x : ℕ) (hx : x<a.L) : f5.memory x=f2.memory x:=
    (e5.liveMemory x (hx.trans_le (a.l_le_v.trans a.v_le_r))).trans
      ((e4.liveMemory x (hx.trans_le a.l_le_v)).trans (e3.liveMemory x hx))
  have lPrefix (x : ℕ) (hx : x<a.V) : f5.memory x=f3.memory x:=
    (e5.liveMemory x (hx.trans_le a.v_le_r)).trans (e4.liveMemory x hx)
  refine ⟨_,_,ex,?_,?_,?_⟩
  · have eq : smallMatrix a.H a.K f5.memory=smallMatrix a.H a.K f2.memory:=by
      ext i j;exact matrix_frame _ _ kPrefix a.weightEnd i j
    change smallMatrix a.H a.K f5.memory=_
    rw [eq,k]
    exact congrArg Matrix.diagonal (funext w)
  · ext i j
    have read:=matrix_frame _ _ lPrefix a.leftEnd i j
    have src:=a.terms_frame pref2 i
    exact read.trans ((l i j).trans (congrArg (fun u : Term a.N=>u.b j) src))
  · ext i j
    have src:=a.terms_frame pref3 j
    exact (tr i j).trans ((r j i).trans (congrArg (fun u : Term a.N=>u.a i) src))

end NLARootBatch.Log.Pack
end
