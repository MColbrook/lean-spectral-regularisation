module

public import SpectralRegularisation.Implementation.RootBatchPencilHistoryWork

@[expose] public section

/-! Specialization of the FFT characteristic-pair execution to the
nonzero starter and an arbitrary number of retained batch records.
The diagonal weights and both rectangular factor arrays are given
by their values in memory. All returned polynomial words refer to
the decoded current matrix in the original basis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Log
open Matrix Polynomial DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLAFFTClientReferenceCauchyPencilCharpolyValues NLAFFTClientReferenceCauchyPencilPairRoot
  NLAFFTClientReferenceCauchyPencilPairProgram NLAPolynomialDegree

structure PencilPorts (n h lambda K L R x y top : ℕ) (s : MachineState) : Prop where
  dim : s.indices 50100=n
  rank : s.indices 50101=h
  node : s.indices 50102=lambda
  weight : s.indices 50103=K
  left : s.indices 50104=L
  right : s.indices 50105=R
  xptr : s.indices 50106=x
  yptr : s.indices 50107=y
  arena : s.indices 50108=top
  muLive : lambda+2*n≤top
  weightLive : K+2*h*h≤top
  leftLive : L+2*h*n≤top
  rightLive : R+2*n*h≤top
  xLive : x+2*n≤top
  yLive : y+2*n≤top

theorem physical_history_pencil {n k base lambda K L R x y top : ℕ}
    (hn : 0<n) (μ : Fin n→ℂ) (seed : Term n) (X W : CMatrix n) (wx : W*X=1) (s : MachineState)
    (pc : s.pc=0) (ports : PencilPorts n (k+1) lambda K L R x y top s) (norm : ∀ i,‖μ i‖≤2)
    (rootWords : lambdaVector n lambda s.memory=μ)
    (weightWords : smallMatrix (k+1) K s.memory=Matrix.diagonal (fun j=>(ledgerTerms seed base k s.memory j).t))
    (rowWords : leftMatrix n (k+1) L s.memory=fun i j=>(ledgerTerms seed base k s.memory i).b j)
    (colWords : rightMatrix n (k+1) R s.memory=fun i j=>(ledgerTerms seed base k s.memory j).a i)
    (xWord : lambdaVector n x s.memory=(inputTerm n s).a)
    (yWord : lambdaVector n y s.memory=(inputTerm n s).b) :
    let B:=currentMatrix (X*(Matrix.diagonal μ+coord seed)*W) X W base k s.memory
    ∃ (t : ℕ) (f : MachineState) (q : Polynomial ℂ),
      execute (pencilProgram 32) t s=some f ∧ Halted (pencilProgram 32) f ∧
      t≤clock 32 n (k+1) ∧ q.natDegree<n ∧
      (∀ z : ℂ,(B+z • actualDirection X W s).charpoly=B.charpoly-C z*q) ∧
      (∀ i<n+1,NLAPolynomialDegree.readComplex f.memory (f.indices 15) i=B.charpoly.coeff i) ∧
      (∀ i<n+1,NLAPolynomialDegree.readComplex f.memory (f.indices 17) i=q.coeff i) ∧
      (top≤f.indices 18 ∧ f.indices 15+2*(n+1)≤f.indices 18 ∧ f.indices 17+2*(n+1)≤f.indices 18) ∧
      (∀ a,a<top → f.memory a=s.memory a) ∧
      (∀ i,50300 ≤ i → f.indices i=s.indices i) ∧ (∀ i,32 ≤ i → f.registers i=s.registers i) := by
  let B:=currentMatrix (X*(Matrix.diagonal μ+coord seed)*W) X W base k s.memory
  let M:=representedMatrix n (k+1) lambda K L R s.memory
  let T:=NLAFFTClientReferenceCauchyPencilAugmentationAlgebra.augmentedMatrix n (k+1) lambda K L R x y s.memory
  have Bsim : B=X*M*W:=by rw [show B=_ from ledger_coords μ seed X W base k s.memory];rw [show M=_ from read_low_rank μ _ _ rootWords weightWords rowWords colWords]
  have cp : B.charpoly=M.charpoly:=by rw [Bsim];exact NLARootFirstIndividualPencil.conjugate_charpoly _ _ _ wx
  have rx : ∀ i : ℕ,i<n → ‖NLAPolynomialDegree.readComplex s.memory lambda i‖≤2:=by
    intro i hi;have e:=congrFun rootWords (⟨i,hi⟩:Fin n)
    change NLAPolynomialDegree.readComplex s.memory lambda i=μ ⟨i,hi⟩ at e
    rw [e];exact norm ⟨i,hi⟩
  obtain ⟨t,f,h⟩:=pencilProgram_correct 32 n (k+1) lambda K L R x y top (by decide) s pc ports.dim ports.rank
    ports.node ports.weight ports.left ports.right ports.xptr ports.yptr ports.arena ports.muLive ports.weightLive
    ports.leftLive ports.rightLive ports.xLive ports.yLive rx
  let q:=M.charpoly-T.charpoly
  have monic (A : CMatrix n) : Polynomial.IsMonicOfDegree A.charpoly n:=
    ⟨by simpa only [Fintype.card_fin] using Matrix.charpoly_natDegree_eq_dim A,A.charpoly_monic⟩
  refine ⟨t,f,q,h.execution,h.halted,h.clock,Polynomial.IsMonicOfDegree.natDegree_sub_lt (Nat.ne_of_gt hn) (monic M) (monic T),
    ?_,?_,?_,?_,fun a ha=>h.frame.memory a (Or.inl ha),h.frame.indices,h.frame.reals⟩
  · intro z
    have sim : X*(M+z • rowOuter (inputTerm n s).a (inputTerm n s).b)*W=B+z • actualDirection X W s:=by
      rw [Bsim,actual_direction_coords,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
      change _+z • (X*Matrix.vecMulVec _ _*W)=_
      rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul];rfl
    rw [←sim,NLARootFirstIndividualPencil.conjugate_charpoly _ _ _ wx,cp]
    have eq:=h.pencil z
    rw [xWord,yWord] at eq
    have ordinary : outerProduct (inputTerm n s).a (fun j=>star ((inputTerm n s).b j))=rowOuter (inputTerm n s).a (inputTerm n s).b:=by
      ext i j;simp [outerProduct,rowOuter]
    rw [ordinary] at eq
    exact eq
  · intro i hi;rw [h.pPointer,cp];exact h.p i hi
  · intro i hi;rw [h.qPointer];exact h.q i hi
  · rw [h.scratchStart,h.pPointer,h.qPointer]
    unfold scratch qBase coefficientBase NLAReferenceCauchyPencilAugmentationData.endAddress
      NLAReferenceCauchyPencilAugmentationData.rBase NLAReferenceCauchyPencilAugmentationData.lBase
      NLAReferenceCauchyPencilAugmentationData.kBottom NLAReferenceCauchyPencilAugmentationData.kBase
    omega

end NLARootBatch.Log
end
