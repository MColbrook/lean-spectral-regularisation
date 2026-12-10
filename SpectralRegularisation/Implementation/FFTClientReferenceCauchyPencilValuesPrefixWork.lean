module

/- Attributed higher-client port of ReferenceCauchyPencilValuesPrefixWork; original guarded
source SHA256 55c47575cc03162206fe397311a58983649997bad091568445d67260291375f0. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilValuesDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilValuesPrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAReferenceCauchyPencilLayout NLAFFTClientReferenceCauchyPencilKTableFrames
open NLAFFTClientReferenceCauchyPencilValuesProgram NLAFFTClientReferenceCauchyPencilValuesCalls
open NLAFFTClientReferenceCauchyPencilValuesData

theorem callResult_memory (radix b next : ℕ) (s : MachineState) :
    (callResult radix b next s).memory=s.memory := rfl
theorem callResult_pc (radix b next : ℕ) (s : MachineState) :
    (callResult radix b next s).pc=address radix next := rfl

structure PrefixOutput (radix n k lambda K L R B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (valuesProgram radix) ticks initial=some final
  pc : final.pc=address radix 2
  cache : Cached (samples n) k (outputBase radix n k B) final
  count : final.indices 43400=samples n
  size : final.indices 43401=k
  table : final.indices 43402=productEnd n k B
  p0 : final.indices 43403=p0Base n k (productEnd n k B)
  output : final.indices 43404=outputBase radix n k B
  arena : final.indices 43405=arenaBase radix n k B
  values : ∀j,j < samples n →
    NLAReferenceCauchyPencilDeterminantSweep.nodeValue k (productEnd n k B)
      (p0Base n k (productEnd n k B)) j final.memory=
      pencilValue n k lambda K L R j initial.memory
  memory : ∀x,x < B ∨ outputBase radix n k B≤x → final.memory x=initial.memory x
  indices : ∀i,48800≤ i → final.indices i=initial.indices i
  reals : ∀i,32≤ i → final.registers i=initial.registers i
  clock : ticks≤NLAFFTClientReferenceCauchyPencilKSMatrixProgram.clock radix n k+23

theorem prefix_correct (radix n k lambda K L R B : ℕ) (hRadix : 32≤radix)
    (s : MachineState) (hp : s.pc=0)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hLambda : lambda+2*n≤B) (hKs : K+2*k*k≤B)
    (hLs : L+2*k*n≤B) (hRs : R+2*n*k≤B)
    (hNorm : ∀i,i < n → ‖readComplex s.memory lambda i‖≤2) :
    ∃ticks final,PrefixOutput radix n k lambda K L R B ticks s final := by
  obtain ⟨tm,mat,ht⟩:=NLAFFTClientReferenceCauchyPencilKSMatrixRoot.matrixProgram_correct
    radix n k lambda K L R B hRadix {s with pc:=0} rfl hn hk hlambda hK hL hR hB
    hLambda hKs hLs hRs hNorm
  let afterMatrix:=callResult radix 0 1 mat
  have hMatrix : execute (valuesProgram radix) (tm+1) s=some afterMatrix :=
    execute_call radix 0 1 (NLAFFTClientReferenceCauchyPencilKSMatrixProgram.matrixProgram radix)
      (by decide) rfl s mat (by simpa [address] using hp) tm ht.execution ht.halted
  let args:=prepared radix 1 2 sweepAssignments afterMatrix
  have hArgs:=sweep_arguments radix (samples n) k (productEnd n k B)
    (outputBase radix n k B) afterMatrix ht.count ht.size ht.table ht.frontier
  have hSetup : execute (valuesProgram radix) 22 afterMatrix=some args :=
    setup_execution radix 1 2 sweepAssignments (by decide) rfl afterMatrix
      (callResult_pc radix 0 1 mat)
  have hMemArgs : args.memory=mat.memory :=
    (prepared_memory radix 1 2 sweepAssignments afterMatrix).trans
      (callResult_memory radix 0 1 mat)
  refine ⟨tm+23,args,?_,prepared_pc radix 1 2 sweepAssignments afterMatrix,hArgs.1,
    hArgs.2.1,hArgs.2.2.1,hArgs.2.2.2.1,?_,hArgs.2.2.2.2.2.1,hArgs.2.2.2.2.2.2,
    ?_,?_,?_,?_,?_⟩
  · rw [show tm+23=(tm+1)+22 by omega,execute_add,hMatrix,Option.bind_some]
    exact hSetup
  · simpa only [p0Base,matrixGapEnd,Nat.mul_assoc] using hArgs.2.2.2.2.1
  · intro j hj
    rw [hMemArgs]
    exact nodeValue_output radix n k lambda K L R B tm {s with pc:=0} mat ht j hj
  · intro x hx
    rw [hMemArgs]
    exact ht.memory x hx
  · intro i hi
    exact (setting_high radix 1 2 sweepAssignments afterMatrix (Or.inl rfl) i hi).trans
      (ht.indices i (by omega))
  · intro i hi
    exact (congrFun (prepared_reals radix 1 2 sweepAssignments afterMatrix) i).trans
      (ht.reals i hi)
  · have h:=ht.clock
    omega

end NLAFFTClientReferenceCauchyPencilValuesPrefix
