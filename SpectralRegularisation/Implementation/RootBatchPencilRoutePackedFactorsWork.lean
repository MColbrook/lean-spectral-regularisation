module

public import SpectralRegularisation.Implementation.RootBatchPencilPackFactorsWork
public import SpectralRegularisation.Implementation.RootBatchPencilRecordBankWork

@[expose] public section

/-! Route the freshly written arrays, original nodes and coordinate factors
to the FFT pencil consumer. The packed matrices are decoded directly from
the final machine state and the starter-inclusive input record bank. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Log
  NLAFFTClientReferenceCauchyPencilCharpolyValues

def publishAreas : List Assignment := [.literal 131210 0,
  .add 50100 131200 131210,.add 50101 131201 131210,.add 50102 131141 131210,
  .add 50103 131204 131210,.add 50104 131205 131210,.add 50105 131207 131210,
  .add 50106 130803 131210,.add 50107 130804 131210,.add 50108 131208 131210]
def routedFactors := sequenceProgram factorsCode (program publishAreas)

theorem publish_areas (s : MachineState) : let f:=run publishAreas s
    (f.indices 50100=s.indices 131200 ∧ f.indices 50101=s.indices 131201 ∧ f.indices 50102=s.indices 131141 ∧
    f.indices 50103=s.indices 131204 ∧ f.indices 50104=s.indices 131205 ∧ f.indices 50105=s.indices 131207 ∧
    f.indices 50106=s.indices 130803 ∧ f.indices 50107=s.indices 130804 ∧ f.indices 50108=s.indices 131208) ∧
    (∀ i : ℕ, 128000 ≤ i → i≠131210 → f.indices i=s.indices i) := by
  intro f;constructor
  · simp [f,publishAreas,run,applyAssignment,destination,value,Function.update]
  · intro i hi clean;apply run_index_outside;intro w hw
    have ne : i∉publishAreas.map destination:=by simp [publishAreas,destination];omega
    exact fun eq=>ne (List.mem_map.mpr ⟨w,hw,eq.symm⟩)

theorem prepare_factors (a : Arena) (s : MachineState) (pc : s.pc=0) (ps : a.Ports s)
    (endPtr : s.indices 131208=a.R+2*a.N*a.H)
    (nodes : s.indices 131141+2*a.N≤a.T) (xa : s.indices 130803+2*a.N≤a.T) (ya : s.indices 130804+2*a.N≤a.T) :
    let top:=a.R+2*a.N*a.H
    ∃ t f,PackStep routedFactors (factorsClock a+11) a.T s f t ∧
      PencilPorts a.N a.H (s.indices 131141) a.K a.L a.R (s.indices 130803) (s.indices 130804) top f ∧
      smallMatrix a.H a.K f.memory=Matrix.diagonal (fun i : Fin a.H=>(storedTerm a.N (recordBase a.N a.B i.val) f.memory).t) ∧
      leftMatrix a.N a.H a.L f.memory=(fun i j=>(storedTerm a.N (recordBase a.N a.B i.val) f.memory).b j) ∧
      rightMatrix a.N a.H a.R f.memory=(fun i j=>(storedTerm a.N (recordBase a.N a.B j.val) f.memory).a i) := by
  intro top
  obtain ⟨t,g,e,w,l,r⟩:=factors_execute a s pc ps
  let d:={g with pc:=0}
  let f:=run publishAreas d
  have ep:=program_correct publishAreas d rfl
  obtain ⟨args,keep⟩:=publish_areas d
  obtain ⟨pn,ph,pb,pt,pk,pl,pv,pr⟩:=e.ports ps
  have fr (i : ℕ) (lt : i<a.T) : f.memory i=s.memory i:=
    (congrFun (run_memory publishAreas d) i).trans (e.liveMemory i lt)
  have old (i : Fin a.H):=a.terms_frame fr i
  have mem : f.memory=g.memory:=run_memory publishAreas d
  have origin (i : ℕ) (hi : 128000 ≤ i) (cl : i<131210 ∨ 131215 < i) : d.indices i=s.indices i:=e.nat i hi cl
  have argv:=args;obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8⟩:=argv
  have order : a.T≤top:=by dsimp [top];have:=a.t_le_k;have:=a.k_le_l;have:=a.l_le_v;have:=a.v_le_r;omega
  have ex:=execute_sequence _ _ s g f t 10 e.execute e.halt ep.1
  refine ⟨_,_,⟨ex,halted_sequence _ _ _ ep.2.1,by have:=e.cost;omega,fr,
    fun i hi cl=>(keep _ hi (by omega)).trans (e.nat i hi cl),
    fun i hi=>(congrFun (run_reals publishAreas d) i).trans (e.real i hi)⟩,?_,?_,?_,?_⟩
  · exact ⟨x0.trans pn,x1.trans ph,x2.trans (origin _ (by decide) (by decide)),x3.trans pk,x4.trans pl,x5.trans pr,
      x6.trans (origin _ (by decide) (by decide)),x7.trans (origin _ (by decide) (by decide)),
      x8.trans ((origin _ (by decide) (by decide)).trans endPtr),nodes.trans order,
      a.weightEnd.trans (by dsimp [top];have:=a.l_le_v;have:=a.v_le_r;omega),
      a.leftEnd.trans (by dsimp [top];have:=a.v_le_r;omega),le_rfl,xa.trans order,ya.trans order⟩
  · change smallMatrix a.H a.K f.memory=Matrix.diagonal _
    calc
      _=smallMatrix a.H a.K g.memory:=by rw [mem]
      _=Matrix.diagonal (fun i : Fin a.H=>(storedTerm a.N (recordBase a.N a.B i.val) s.memory).t):=w
      _=_:=congrArg Matrix.diagonal (funext fun i=>congrArg Term.t (old i).symm)
  · ext i j;change NLAPolynomialDegree.readComplex f.memory a.L (i.val*a.N+j.val)=_
    rw [mem]
    exact (congrFun (congrFun l i) j).trans (congrArg (fun u : Term a.N=>u.b j) (old i).symm)
  · ext i j;change NLAPolynomialDegree.readComplex f.memory a.R (i.val*a.H+j.val)=_
    rw [mem]
    exact (congrFun (congrFun r i) j).trans (congrArg (fun u : Term a.N=>u.a i) (old j).symm)

end NLARootBatch.Log.Pack
end
