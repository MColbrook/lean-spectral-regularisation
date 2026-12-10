module

public import SpectralRegularisation.Implementation.RootBatchLogRootGeometryWork
public import SpectralRegularisation.Implementation.RootMatchedRepresentedReferenceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLARootBatch.Log NLAFFTClientReferenceCauchyPencilCharpolyValues
  NLARootLocalStagePotential NLAResolventTrueVectors NLARootIndividualReference NLALocalIterationImplicitReference
open scoped Matrix.Norms.L2Operator
theorem aligned_source_at_packed_pencil {n h r l lam K L R xp wp top:ℕ} (b:MachineState) (abi:RootInputs n h lam K L R xp wp top b)
    (p:Parameters) (hn:n=p.n) (hL:b.indices 91010=p.L) (D:SourceData n r l) (dh:D.H=H p)
    (terms:Fin h→Term n) (mat:D.B=D.X₀*(Matrix.diagonal D.eigenvals+∑ i,coord (terms i))*D.W₀)
    (live:lam+2*n≤top ∧ K+2*h*h≤top ∧ L+2*h*n≤top ∧ R+2*n*h≤top ∧ xp+2*n*n≤top ∧ wp+2*n*n≤top)
    (bx:NLALocalIterationStoredReference.squareWords n xp b.memory=D.X₀)
    (bw:NLALocalIterationStoredReference.squareWords n wp b.memory=D.W₀)
    (nodes:lambdaVector n lam b.memory=D.eigenvals)
    (small:smallMatrix h K b.memory=Matrix.diagonal (fun i=>(terms i).t))
    (rows:leftMatrix n h L b.memory=fun i j=>(terms i).b j)
    (cols:rightMatrix n h R b.memory=fun i j=>(terms j).a i)
    (inv:D.W₀*D.X₀=1) (norm:‖D.B‖≤2) (oldnorm:∀ i,‖D.eigenvals i‖≤2):
    ∃ (t:ℕ) (f:MachineState) (D':SourceData n r l),
      execute NLARootAdoptionRoot.rootProgram t {b with pc:=0}=some f ∧ Halted NLARootAdoptionRoot.rootProgram f ∧
      (t:ℝ)≤NLARootAdoptionRoot.timeBudget {b with pc:=0} ∧ Result (NLARootAdoptionPrecisionProgram.prepared {b with pc:=0}) f ∧
      D'.B=D.B ∧ D'.X₀=D.X₀ ∧ D'.W₀=D.W₀ ∧ D'.eigenvals=D.eigenvals ∧ D'.Q=D.Q ∧ D'.F=D.F ∧ D'.S=D.S ∧ D'.H=D.H ∧
      ∀ i,‖NLAPolynomialDegree.readComplex f.memory (f.indices 96081) i.val-D'.μ i‖≤eta p*(D'.H⁻¹)^(100*n):=by
  have ne:=abi.size;cases ne
  have rep:=read_low_rank D.eigenvals terms b.memory nodes small rows cols
  have geo:=growing_root_geometry b abi D.dimension D.X₀ D.W₀ D.B D.eigenvals _ live bx bw rep mat inv norm nodes oldnorm
  have P:D.B=NLALocalIterationImplicitReference.currentMatrix b:=by
    unfold NLALocalIterationImplicitReference.currentMatrix
    change D.B=NLALocalIterationStoredReference.squareWords (b.indices 0) (b.indices 19) b.memory*
      representedMatrix (b.indices 0) (b.indices 1) (b.indices 15) (b.indices 16) (b.indices 17) (b.indices 18) b.memory*
      NLALocalIterationStoredReference.squareWords (b.indices 0) (b.indices 20) b.memory
    rw [abi.x,abi.w,abi.width,abi.nodes,abi.core,abi.left,abi.right,bx,bw,rep]
    exact mat
  obtain ⟨t,f,D',go,stop,time,G,_,db,dx,dw,dl,dq,df,ds,dh',_,_,accuracy⟩:=matched_for_represented b p D geo hn hL dh P
  exact ⟨t,f,D',go,stop,time,G,db,dx,dw,dl,dq,df,ds,dh',accuracy⟩
end NLARootBatch.Log.Pack
end
