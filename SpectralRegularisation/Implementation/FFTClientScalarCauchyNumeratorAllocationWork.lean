module

/- Attributed higher-client port of ScalarCauchyNumeratorAllocationWork; original guarded
source SHA256 61ed3b936e4242891b763fea5b5dcbc30a937a46d9a2d49acaf312d6c08de9c8. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyNumeratorExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyNumeratorExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAFFTClientScalarCauchyNumeratorProgram NLAFFTClientScalarCauchyNumeratorSetup
open NLAPolynomialProductTreeLayout NLAFFTClientPolynomialWeightedTreeInvariant

theorem rootProgram_allocated (k m pointsBase leftBase rightBase B : ℕ) (hk : 32 ≤ k)
    (points a b : ℕ→ℂ) (s : MachineState) (hp : s.pc=0)
    (hInput : Inputs m pointsBase leftBase rightBase B s)
    (hPointsBefore : pointsBase+2*m≤B) (hLeftBefore : leftBase+2*m≤B)
    (hRightBefore : rightBase+2*m≤B)
    (hPoints : ∀ i<m,readComplex s.memory pointsBase i=points i)
    (hLeft : ∀ i<m,readComplex s.memory leftBase i=a i)
    (hRight : ∀ i<m,readComplex s.memory rightBase i=b i) :
    ∃ ticks f,execute (rootProgram k) ticks s=some f ∧ Halted (rootProgram k) f ∧
      f.pc=address k 4 ∧ ticks≤26*m+NLAFFTClientPolynomialWeightedTreeExecution.treeClock k m+25 ∧
      f.indices 3114=2^Nat.clog 2 m+1 ∧
      f.indices 3115=levelBase (treeBase m B) (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m) ∧
      f.indices 3120=endAddress k m B ∧
      f.indices 3116=levelBase (weightedBase k (treeBase m B) (Nat.clog 2 m))
        (2*(67*k+4)) (Nat.clog 2 m) (Nat.clog 2 m) ∧
      (∀ i<f.indices 3114,readComplex f.memory (f.indices 3116) i=
        (NLAScalarCauchyNumeratorAlgebra.numerator m points a b).coeff i) ∧
      (∀ i<2^Nat.clog 2 m+1,readComplex f.memory
        (levelBase (treeBase m B) (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m)) i=
        (NLAPolynomialInterpolationAlgebra.pointProduct m points).coeff i) ∧
      (∀ x : ℕ,x<B ∨ endAddress k m B≤x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,42110 ≤ i → f.indices i=s.indices i) ∧
      (∀ i : ℕ,32 ≤ i → f.registers i=s.registers i) := by
  let u:=prepared k 0 1 productAssignments s
  have heU : execute (rootProgram k) 6 s=some u :=
    setup_execution k 0 1 productAssignments (by decide) rfl s hp
  have huFields : u.indices 0=m ∧ u.indices 15=leftBase ∧ u.indices 16=rightBase ∧ u.indices 17=B := by
    simp [u,prepared,callResult,NLAToomDFSController.jumpState,relocateState,run,productAssignments,
      applyAssignment,destination,value,hInput.count,hInput.left,hInput.right,hInput.arena]
  have hmU : u.memory=s.memory:=prepared_memory k 0 1 productAssignments s
  have hiU : ∀ i : ℕ,42010 ≤ i → u.indices i=s.indices i := by
    intro i hi
    apply prepared_index
    simp [productAssignments,destination]
    omega
  obtain ⟨ta,rawA,heA,hhA,htA,hpcA,hcountA,hweights,hmA,hiA,hrA⟩:=
    NLAComplexProductArray.arrayProgram_correct m leftBase rightBase B a b
      (Or.inl hLeftBefore) (Or.inl hRightBefore) {u with pc:=0} rfl
      huFields.1 huFields.2.1 huFields.2.2.1 huFields.2.2.2
      (by simpa only [hmU] using hLeft) (by simpa only [hmU] using hRight)
  let v:=callResult k 1 2 rawA
  have heV : execute (rootProgram k) (ta+1) u=some v :=
    execute_call k 1 2 NLAComplexProductArrayProgram.arrayProgram (by decide) rfl u rawA rfl ta heA hhA
  have hmV : ∀ x : ℕ,x<B ∨ B+2*m≤x → v.memory x=s.memory x := by
    intro x hx
    exact (hmA x hx).trans (congrFun hmU x)
  have hiV : ∀ i : ℕ,42010 ≤ i → v.indices i=s.indices i := by
    intro i hi
    exact (hiA i hi).trans (hiU i hi)
  have hrV : ∀ i : ℕ,8 ≤ i → v.registers i=s.registers i := by
    intro i hi
    exact (hrA i hi).trans (congrFun (prepared_registers k 0 1 productAssignments s) i)
  have hvInput : Inputs m pointsBase leftBase rightBase B v :=
    hInput.transfer m pointsBase leftBase rightBase B (fun i hi=>hiV i (by omega))
  let w:=prepared k 2 3 treeAssignments v
  have heW : execute (rootProgram k) 8 v=some w :=
    setup_execution k 2 3 treeAssignments (by decide) rfl v rfl
  have hwFields : w.indices 0=m ∧ w.indices 15=pointsBase ∧ w.indices 16=B ∧ w.indices 17=treeBase m B := by
    simp [w,prepared,callResult,NLAToomDFSController.jumpState,relocateState,run,treeAssignments,
      applyAssignment,destination,value,hvInput.count,hvInput.nodes,hvInput.arena,treeBase]
  have hmW : w.memory=v.memory:=prepared_memory k 2 3 treeAssignments v
  have hpointV : ∀ i<m,readComplex w.memory pointsBase i=points i := by
    intro i hi
    rw [hmW]
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory v.memory pointsBase m B
      (fun x hx=>hmV x (Or.inl hx)) hPointsBefore i hi).trans (hPoints i hi)
  obtain ⟨tt,rawT,heT,hhT,hpcT,htT,hsizeT,hLT,hdepthT,hrootT,hcapT,hprodPointer,hScratchPointer,houtT,hnumT,hrowsT,hweightedT,hmT,hiT,hrT⟩:=
    NLAFFTClientScalarCauchyWeightedTreePointers.rootProgram_with_pointers k m pointsBase B (treeBase m B) hk
      points (fun i=>a i*b i) (by unfold treeBase;omega) (by unfold treeBase;omega)
      {w with pc:=0} rfl hwFields.1 hwFields.2.1 hwFields.2.2.1 hwFields.2.2.2 hpointV
      (by simpa only [hmW,v,callResult,NLAToomDFSController.jumpState,relocateState] using hweights)
  let f:=callResult k 3 4 rawT
  have heF : execute (rootProgram k) (tt+1) w=some f :=
    execute_call k 3 4 (NLAFFTClientPolynomialWeightedTreeProgram.rootProgram k) (by decide) rfl w rawT rfl tt heT hhT
  have hpF : f.pc=address k 4:=rfl
  refine ⟨6+(ta+1)+8+(tt+1),f,?_,root_halted k f hpF,hpF,by omega,hcapT,hprodPointer,hScratchPointer,houtT,?_,?_,?_,?_,?_⟩
  · rw [execute_add,execute_add,execute_add,heU,Option.bind_some,heV,Option.bind_some,heW,Option.bind_some]
    exact heF
  · simpa only [NLAScalarCauchyNumeratorAlgebra.numerator,f,callResult,
      NLAToomDFSController.jumpState,relocateState] using hnumT
  · intro i hi
    have hrow:=hrowsT (Nat.clog 2 m) le_rfl 0 (by simp [nodeCount_last]) i hi
    rw [NLAPolynomialProductTreeProduct.root_eq_pointProduct m (Nat.clog 2 m) points hsizeT] at hrow
    simpa only [Nat.zero_mul,Nat.add_zero,NLAPolynomialProductTreeProduct.pointProduct,
      NLAPolynomialInterpolationAlgebra.pointProduct,Lagrange.nodal,f,callResult,
      NLAToomDFSController.jumpState,relocateState] using hrow
  · intro x hx
    have hEnd:=endAddress_ge k m B
    have hmem:=hmT x (show x<treeBase m B ∨ endAddress k m B≤x by
      rcases hx with hx|hx
      · left;unfold treeBase;omega
      · exact Or.inr hx)
    exact hmem.trans ((congrFun hmW x).trans (hmV x (by
      rcases hx with hx|hx
      · exact Or.inl hx
      · right;unfold treeBase at hEnd;omega)))
  · intro i hi
    have hwI : w.indices i=v.indices i := by
      apply prepared_index
      simp [treeAssignments,destination]
      omega
    exact (hiT i (by omega)).trans (hwI.trans (hiV i (by omega)))
  · intro i hi
    exact (hrT i hi).trans ((congrFun (prepared_registers k 2 3 treeAssignments v) i).trans (hrV i (by omega)))

end NLAFFTClientScalarCauchyNumeratorExecution
