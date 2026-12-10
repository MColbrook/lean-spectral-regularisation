module

public import SpectralRegularisation.Implementation.ReferenceCauchyPencilAugmentationKWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAReferenceCauchyPencilAugmentationRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAReferenceCauchyPencilAugmentationProgram NLAReferenceCauchyPencilAugmentationCalls
open NLAReferenceCauchyPencilAugmentationData NLAReferenceCauchyPencilAugmentationFrames

structure Output (radix n k K L R x y B ticks : ℕ) (initial final : MachineState) : Prop where
  execution : execute (augmentationProgram radix) ticks initial=some final
  halted : Halted (augmentationProgram radix) final
  count : final.indices 0=n
  order : final.indices 1=k+1
  kPointer : final.indices 15=kBase k B
  lPointer : final.indices 16=lBase k B
  rPointer : final.indices 17=rBase n k B
  frontier : final.indices 18=endAddress n k B
  kTop : ∀i,i < k → ∀j,j < k → readComplex final.memory (kBase k B) (i*(k+1)+j)=
    readComplex initial.memory K (i*k+j)
  kTopLast : ∀i,i < k → readComplex final.memory (kBase k B) (i*(k+1)+k)=0
  kBottomZeros : ∀j,j < k → readComplex final.memory (kBottom k B) j=0
  kBottomLast : readComplex final.memory (kBottom k B) k=1
  left : ∀i,i < k*n → readComplex final.memory (lBase k B) i=readComplex initial.memory L i
  leftLast : ∀j,j < n → readComplex final.memory (lBase k B) (k*n+j)=readComplex initial.memory y j
  right : ∀i,i < n → ∀j,j < k → readComplex final.memory (rBase n k B) (i*(k+1)+j)=
    readComplex initial.memory R (i*k+j)
  rightLast : ∀i,i < n → readComplex final.memory (rBase n k B) (i*(k+1)+k)=
    readComplex initial.memory x i
  frame : Frame B (endAddress n k B) initial final
  clock : ticks ≤ NLAReferenceCauchyPencilAugmentationProgram.clock n k

theorem augmentationProgram_correct (radix n k K L R x y B : ℕ) (s : MachineState)
    (hp : s.pc=0) (hn : s.indices 49900=n) (hk : s.indices 49901=k)
    (hK : s.indices 49902=K) (hL : s.indices 49903=L) (hR : s.indices 49904=R)
    (hx : s.indices 49905=x) (hy : s.indices 49906=y) (hB : s.indices 49907=B)
    (hKs : K+2*k*k ≤ B) (hLs : L+2*k*n ≤ B) (hRs : R+2*n*k ≤ B)
    (hxs : x+2*n ≤ B) (hys : y+2*n ≤ B) :
    ∃ticks final,Output radix n k K L R x y B ticks s final := by
  rcases layout_order n k B with ⟨hBk,hkb,hbl,hlr,hre⟩
  obtain ⟨tk,kDone,hKDone⟩:=NLAReferenceCauchyPencilAugmentationK.augmentation_k_prefix
    radix n k K L R x y B s hp hn hk hK hL hR hx hy hB hKs
  let leftArgs:=prepared radix 6 7 leftAssignments kDone
  have hLeftArgs : execute (augmentationProgram radix) 6 kDone=some leftArgs := by
    simpa [leftArgs,leftAssignments] using setup_execution radix 6 7 leftAssignments (by decide) rfl kDone hKDone.pc
  have hcLeftArgs:=cached_prepared radix 6 7 n k K L R x y B kDone hKDone.cached
    leftAssignments (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨l0,l1,l2,l3,l4⟩:=left_arguments radix n k K L R x y B kDone hKDone.cached
  let leftStart : MachineState:={leftArgs with pc:=0}
  obtain ⟨tl,left,hLeft⟩:=NLAOrdinaryComplexConcatenateRoot.concatProgram_correct
    (k*n) n L y (lBase k B) leftStart rfl l0 l1 l2 l3 l4
      (by nlinarith only [hLs,hBk,hkb,hbl]) (by omega)
  let leftDone:=callResult radix 7 8 left
  have hLeftRun : execute (augmentationProgram radix) (tl+1) leftArgs=some leftDone :=
    execute_call radix 7 8 (NLAOrdinaryComplexConcatenateProgram.concatProgram 0) (by decide) rfl
      leftArgs left (prepared_pc radix 6 7 leftAssignments kDone) tl hLeft.execution hLeft.halted
  have hcLeft : Cached n k K L R x y B left :=
    cached_transfer n k K L R x y B 49900 leftArgs left hcLeftArgs (by decide) hLeft.indices
  have hcLeftDone:=cached_callResult radix 7 8 n k K L R x y B left hcLeft
  have hLeftEnd : lBase k B+2*(k*n+n)=rBase n k B := by unfold rBase;ring
  have fLeftKernel : Frame (lBase k B) (rBase n k B) leftArgs leftDone := by
    refine ⟨?_,fun i hi=>hLeft.indices i (by omega),hLeft.reals⟩
    intro z hz
    apply hLeft.memory z
    rwa [hLeftEnd]
  have fLeft : Frame (lBase k B) (rBase n k B) kDone leftDone :=
    (prepared_frame radix 6 7 _ _ leftAssignments kDone
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans fLeftKernel
  have fKL : Frame B (rBase n k B) s leftDone :=
    hKDone.frame.join fLeft (by omega) hlr
  let rightArgs:=prepared radix 8 9 rightAssignments leftDone
  have hRightArgs : execute (augmentationProgram radix) 6 leftDone=some rightArgs := by
    simpa [rightArgs,rightAssignments] using setup_execution radix 8 9 rightAssignments (by decide) rfl
      leftDone (callResult_pc radix 7 8 left)
  have hcRightArgs:=cached_prepared radix 8 9 n k K L R x y B leftDone hcLeftDone
    rightAssignments (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨r0,r1,r2,r3,r4⟩:=right_arguments radix n k K L R x y B leftDone hcLeftDone
  let rightStart : MachineState:={rightArgs with pc:=0}
  obtain ⟨tr,right,heR,hhR,hRC,_r0,_r1,_r15,_r16,_r17,hRE,hRT,hRM,hRI,hRR⟩:=
    NLAOrdinaryMatrixAppendLoop.matrixProgram_correct n k R x (rBase n k B) rightStart rfl
      r0 r1 r2 r3 r4 (by nlinarith only [hRs,hBk,hkb,hbl,hlr]) (by omega)
  let rightDone:=callResult radix 9 10 right
  have hRightRun : execute (augmentationProgram radix) (tr+1) rightArgs=some rightDone :=
    execute_call radix 9 10 NLAOrdinaryMatrixAppendProgram.matrixProgram (by decide) rfl
      rightArgs right (prepared_pc radix 8 9 rightAssignments leftDone) tr heR hhR
  have hcRight : Cached n k K L R x y B right :=
    cached_transfer n k K L R x y B 49800 rightArgs right hcRightArgs (by decide) hRI
  have hcRightDone:=cached_callResult radix 9 10 n k K L R x y B right hcRight
  have hRightEnd : rBase n k B+n*(2*(k+1))=endAddress n k B := by unfold endAddress;ring
  rw [hRightEnd] at hRM
  have fRightKernel : Frame (rBase n k B) (endAddress n k B) rightArgs rightDone :=
    ⟨hRM,fun i hi=>hRI i (by omega),hRR⟩
  have fRight : Frame (rBase n k B) (endAddress n k B) leftDone rightDone :=
    (prepared_frame radix 8 9 _ _ rightAssignments leftDone
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans fRightKernel
  let final:=prepared radix 10 11 returnAssignments rightDone
  have hReturn : execute (augmentationProgram radix) 7 rightDone=some final := by
    simpa [final,returnAssignments] using setup_execution radix 10 11 returnAssignments (by decide) rfl
      rightDone (callResult_pc radix 9 10 right)
  have fReturn (lo hi : ℕ) : Frame lo hi rightDone final :=
    prepared_frame radix 10 11 lo hi returnAssignments rightDone
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  have fAfterLeft : Frame (rBase n k B) (endAddress n k B) leftDone final :=
    fRight.trans (fReturn _ _)
  have fAfterK : Frame (lBase k B) (endAddress n k B) kDone final :=
    fLeft.join fAfterLeft hlr hre
  have fAll : Frame B (endAddress n k B) s final :=
    fKL.join fAfterLeft (by omega) hre
  obtain ⟨out0,out1,out15,out16,out17,out18⟩:=return_arguments radix n k K L R x y B rightDone hcRightDone
  have hLRun : execute (augmentationProgram radix) (6+(tl+1)) kDone=some leftDone := by
    rw [execute_add,hLeftArgs,Option.bind_some,hLeftRun]
  have hRRun : execute (augmentationProgram radix) (6+(tr+1)) leftDone=some rightDone := by
    rw [execute_add,hRightArgs,Option.bind_some,hRightRun]
  refine ⟨tk+((6+(tl+1))+((6+(tr+1))+7)),final,?_,returned_halted radix rightDone,
    out0,out1,out15,out16,out17,out18,?_,?_,?_,?_,?_,?_,?_,?_,fAll,?_⟩
  · rw [execute_add,hKDone.execution,Option.bind_some,execute_add,hLRun,Option.bind_some,
      execute_add,hRRun,Option.bind_some,hReturn]
  · intro i hi j hj
    rw [fAfterK.read_before (kBase k B) (k*(k+1)) (i*(k+1)+j)
      (by unfold kBottom at hbl;nlinarith only [hbl]) ?_]
    · exact hKDone.top i hi j hj
    · have hr:=Nat.mul_le_mul_right (k+1) (show i+1 ≤ k by omega)
      nlinarith only [hr,hj]
  · intro i hi
    rw [fAfterK.read_before (kBase k B) (k*(k+1)) (i*(k+1)+k)
      (by unfold kBottom at hbl;nlinarith only [hbl]) ?_]
    · exact hKDone.top_last i hi
    · have hr:=Nat.mul_le_mul_right (k+1) (show i+1 ≤ k by omega)
      nlinarith only [hr]
  · intro j hj
    exact (fAfterK.read_before (kBottom k B) (k+1) j (by unfold lBase;omega) (by omega)).trans
      (hKDone.bottom j hj)
  · exact (fAfterK.read_before (kBottom k B) (k+1) k (by unfold lBase;omega) (by omega)).trans
      hKDone.bottom_last
  · intro i hi
    rw [fAfterLeft.read_before (lBase k B) ((k+1)*n) i (by unfold rBase;omega) (by nlinarith only [hi])]
    rw [show leftDone.memory=left.memory from callResult_memory radix 7 8 left]
    have h : readComplex left.memory (lBase k B) i=readComplex kDone.memory L i := by
      simpa only [leftStart,leftArgs,prepared_memory] using hLeft.left_words i hi
    exact h.trans (hKDone.frame.read_before L (k*n) i (by nlinarith only [hLs]) hi)
  · intro j hj
    rw [fAfterLeft.read_before (lBase k B) ((k+1)*n) (k*n+j)
      (by unfold rBase;omega) (by nlinarith only [hj])]
    rw [show leftDone.memory=left.memory from callResult_memory radix 7 8 left]
    have h : readComplex left.memory (lBase k B) (k*n+j)=readComplex kDone.memory y j := by
      simpa only [leftStart,leftArgs,prepared_memory] using hLeft.right_words j hj
    exact h.trans (hKDone.frame.read_before y n j hys hj)
  · intro i hi j hj
    rw [show final.memory=right.memory from (prepared_memory radix 10 11 returnAssignments rightDone).trans
      (callResult_memory radix 9 10 right)]
    have h : readComplex right.memory (rBase n k B) (i*(k+1)+j)=readComplex leftDone.memory R (i*k+j) := by
      simpa only [rightStart,rightArgs,prepared_memory] using hRE i hi j hj
    have hr:=Nat.mul_le_mul_right k (show i+1 ≤ n by omega)
    exact h.trans (fKL.read_before R (n*k) (i*k+j) (by nlinarith only [hRs]) (by nlinarith only [hr,hj]))
  · intro i hi
    rw [show final.memory=right.memory from (prepared_memory radix 10 11 returnAssignments rightDone).trans
      (callResult_memory radix 9 10 right)]
    have h : readComplex right.memory (rBase n k B) (i*(k+1)+k)=readComplex leftDone.memory x i := by
      simpa only [rightStart,rightArgs,prepared_memory] using hRT i hi
    exact h.trans (fKL.read_before x n i hxs hi)
  · have hKC:=hKDone.clock
    have hLC:=hLeft.clock
    unfold NLAReferenceCauchyPencilAugmentationProgram.clock
    omega

end NLAReferenceCauchyPencilAugmentationRoot
