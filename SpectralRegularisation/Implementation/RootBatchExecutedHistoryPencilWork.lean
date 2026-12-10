module

public import SpectralRegularisation.Implementation.RootBatchPhysicalHistoryPencilWork
public import SpectralRegularisation.Implementation.RootBatchRoutePhaseCoefficientsWork

@[expose] public section

/-! Composition of the nonempty FFT pencil and the physical phase ABI
loader. Polynomial and node values are delivered from the executed code
in the very state in which the subsequent discriminant call starts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Log
open Matrix Polynomial DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLAFFTClientReferenceCauchyPencilCharpolyValues NLAFFTClientReferenceCauchyPencilPairRoot
  NLAFFTClientReferenceCauchyPencilPairProgram NLABalancedRecoveryStageSequence NLAExponentialWeightCoefficientProgram

def pencilAndPorts := sequenceProgram (pencilProgram 32) loadPhaseInputs

theorem ready_history_pencil {n k base lambda K L R x y top : ℕ}
    (hn : 0<n) (μ : Fin n→ℂ) (seed : Term n) (X W : CMatrix n) (wx : W*X=1) (s : MachineState)
    (pc : s.pc=0) (ports : PencilPorts n (k+1) lambda K L R x y top s) (norm : ∀ i,‖μ i‖≤2)
    (rootWords : lambdaVector n lambda s.memory=μ)
    (weightWords : smallMatrix (k+1) K s.memory=Matrix.diagonal (fun j=>(ledgerTerms seed base k s.memory j).t))
    (rowWords : leftMatrix n (k+1) L s.memory=fun i j=>(ledgerTerms seed base k s.memory i).b j)
    (colWords : rightMatrix n (k+1) R s.memory=fun i j=>(ledgerTerms seed base k s.memory j).a i)
    (xWord : lambdaVector n x s.memory=(inputTerm n s).a)
    (yWord : lambdaVector n y s.memory=(inputTerm n s).b)
    (dim : s.indices 130800=n) (nodeSaved : s.indices 131141=lambda) :
    let B:=currentMatrix (X*(Matrix.diagonal μ+coord seed)*W) X W base k s.memory
    ∃ (t P Q bound : ℕ) (f : MachineState) (q : Polynomial ℂ),
      execute pencilAndPorts t s=some f ∧ Halted pencilAndPorts f ∧ t≤clock 32 n (k+1)+18 ∧
      PhaseInputs n P Q lambda bound f ∧ top≤bound ∧ q.natDegree<n ∧
      (∀ z : ℂ,(B+z • actualDirection X W s).charpoly=B.charpoly-C z*q) ∧
      (∀ i<n+1,NLAPolynomialDegree.readComplex f.memory P i=B.charpoly.coeff i) ∧
      (∀ i<n+1,NLAPolynomialDegree.readComplex f.memory Q i=q.coeff i) ∧
      (∀ j : Fin n,NLAPolynomialDegree.readComplex f.memory lambda j.val=μ j) ∧
      coefficientInput f=(⟨s.registers 131140,s.registers 131141⟩:ℂ) ∧ f.registers 43=s.registers 106180 ∧
      (∀ v,v<top→f.memory v=s.memory v) ∧ (∀ i,50300 ≤ i → f.indices i=s.indices i) := by
  obtain ⟨t,g,q,ee,h,c,deg,pencil,pw,qw,live,mem,ix,reg⟩:=physical_history_pencil hn μ seed X W wx s pc ports norm
    rootWords weightWords rowWords colWords xWord yWord
  let r:={g with pc:=0}
  have ni : r.indices 131141=lambda:=(ix 131141 (by decide)).trans nodeSaved
  have nr : r.indices 130800=n:=(ix 130800 (by decide)).trans dim
  have ln : r.indices 131141+2*n≤r.indices 18:=by rw [ni];exact ports.muLive.trans live.1
  obtain ⟨last,el,hl,abi,coef,rad,frame,keep⟩:=load_phase_inputs r rfl n nr ln live.2.1 live.2.2
  have ex:=execute_sequence (pencilProgram 32) loadPhaseInputs s g last t 17 ee h el
  have done:=halted_sequence (pencilProgram 32) loadPhaseInputs last hl
  have fr (v : ℕ) (hv : v<top) : last.memory v=s.memory v:=by rw [frame];exact mem v hv
  rw [ni] at abi
  let f:=relocateState (pencilProgram 32).length last
  have abi' : PhaseInputs n (r.indices 15) (r.indices 17) lambda (r.indices 18) f:=
    ⟨⟨abi.g.degreeValue,abi.g.pSource,abi.g.qSource,abi.g.arena⟩,abi.pLength,abi.qLength,abi.count,
      abi.pPtr,abi.qPtr,abi.nodePtr,abi.dim,abi.pLive,abi.qLive,abi.nodesLive⟩
  refine ⟨_,_,_,_,f,q,ex,done,by omega,abi',live.1,deg,pencil,?_,?_,?_,?_,?_,fr,?_⟩
  · intro j hj;change NLAPolynomialDegree.readComplex last.memory _ j=_;rw [frame];exact pw j hj
  · intro j hj;change NLAPolynomialDegree.readComplex last.memory _ j=_;rw [frame];exact qw j hj
  · intro j;exact (read_before _ _ fr ports.muLive j).trans (congrFun rootWords j)
  · change coefficientInput last=_
    rw [coef];change (⟨g.registers 131140,g.registers 131141⟩:ℂ)=_
    rw [reg 131140 (by decide),reg 131141 (by decide)]
  · exact rad.trans (reg 106180 (by decide))
  · intro i hi;exact (keep i (by omega)).trans (ix i hi)

end NLARootBatch.Log
end
