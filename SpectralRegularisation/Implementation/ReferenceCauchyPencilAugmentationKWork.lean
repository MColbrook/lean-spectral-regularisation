module

public import SpectralRegularisation.Implementation.ReferenceCauchyPencilAugmentationFramesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAReferenceCauchyPencilAugmentationK
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAReferenceCauchyPencilAugmentationProgram NLAReferenceCauchyPencilAugmentationCalls
open NLAReferenceCauchyPencilAugmentationData NLAReferenceCauchyPencilAugmentationFrames

structure Output (radix n k K L R x y B ticks : ℕ) (initial final : MachineState) : Prop where
  execution : execute (augmentationProgram radix) ticks initial=some final
  pc : final.pc=address radix 6
  cached : Cached n k K L R x y B final
  top : ∀i,i < k → ∀j,j < k → readComplex final.memory (kBase k B) (i*(k+1)+j)=
    readComplex initial.memory K (i*k+j)
  top_last : ∀i,i < k → readComplex final.memory (kBase k B) (i*(k+1)+k)=0
  bottom : ∀j,j < k → readComplex final.memory (kBottom k B) j=0
  bottom_last : readComplex final.memory (kBottom k B) k=1
  frame : Frame B (lBase k B) initial final
  clock : ticks ≤ NLAOrdinaryMatrixAppendLoop.matrixClock k k+8*k+8*(k+1)+100

theorem augmentation_k_prefix (radix n k K L R x y B : ℕ) (s : MachineState)
    (hp : s.pc=0) (hn : s.indices 49900=n) (hk : s.indices 49901=k)
    (hK : s.indices 49902=K) (hL : s.indices 49903=L) (hR : s.indices 49904=R)
    (hx : s.indices 49905=x) (hy : s.indices 49906=y) (hB : s.indices 49907=B)
    (hKs : K+2*k*k ≤ B) :
    ∃ticks final,Output radix n k K L R x y B ticks s final := by
  have hOrder:=layout_order n k B
  let args:=prepared radix 0 1 setupAssignments s
  have hSetup : execute (augmentationProgram radix) (setupAssignments.length+1) s=some args :=
    setup_execution radix 0 1 setupAssignments (by decide) rfl s (by simpa [address] using hp)
  have hcArgs:=setup_cached radix n k K L R x y B s hn hk hK hL hR hx hy hB
  obtain ⟨z0,z16⟩:=setup_arguments radix n k K L R x y B s hn hk hK hL hR hx hy hB
  let start : MachineState:={args with pc:=0}
  obtain ⟨tz,zeroed,heZ,hhZ,_pcZ,hWords,hZM,_z0,hZI,hZR,hZC⟩:=
    NLAZeroWordArray.zeroProgram_correct (2*k) B start rfl z0 z16
  let first:=callResult radix 1 2 zeroed
  have hZero : execute (augmentationProgram radix) (tz+1) args=some first :=
    execute_call radix 1 2 NLAZeroWordArray.zeroProgram (by decide) rfl args zeroed
      (prepared_pc radix 0 1 setupAssignments s) tz heZ hhZ
  have hcZero : Cached n k K L R x y B zeroed :=
    cached_transfer n k K L R x y B 4 args zeroed hcArgs (by decide) hZI
  have hcFirst:=cached_callResult radix 1 2 n k K L R x y B zeroed hcZero
  have fZeroKernel : Frame B (kBase k B) args first := by
    refine ⟨?_,fun i hi=>hZI i (by omega),fun i hi=>hZR i (by omega)⟩
    intro z hz
    exact hZM z (by simpa only [kBase] using hz)
  have fZero : Frame B (kBase k B) s first :=
    (prepared_frame radix 0 1 B (kBase k B) setupAssignments s (Or.inl rfl)).trans fZeroKernel
  let topArgs:=prepared radix 2 3 kTopAssignments first
  have hTopArgs : execute (augmentationProgram radix) 6 first=some topArgs := by
    simpa [topArgs,kTopAssignments] using setup_execution radix 2 3 kTopAssignments (by decide) rfl
      first (callResult_pc radix 1 2 zeroed)
  have hcTopArgs:=cached_prepared radix 2 3 n k K L R x y B first hcFirst
    kTopAssignments (Or.inl rfl)
  obtain ⟨t0,t1,t2,t3,t4⟩:=kTop_arguments radix n k K L R x y B first hcFirst
  let topStart : MachineState:={topArgs with pc:=0}
  obtain ⟨tt,top,heT,hhT,hTC,_t0,_t1,_t15,_t16,_t17,hTE,hTT,hTM,hTI,hTR⟩:=
    NLAOrdinaryMatrixAppendLoop.matrixProgram_correct k k K B (kBase k B) topStart rfl
      t0 t1 t2 t3 t4 (by unfold kBase;nlinarith only [hKs]) (by rfl)
  let topDone:=callResult radix 3 4 top
  have hTop : execute (augmentationProgram radix) (tt+1) topArgs=some topDone :=
    execute_call radix 3 4 NLAOrdinaryMatrixAppendProgram.matrixProgram (by decide) rfl topArgs top
      (prepared_pc radix 2 3 kTopAssignments first) tt heT hhT
  have hcTop : Cached n k K L R x y B top :=
    cached_transfer n k K L R x y B 49800 topArgs top hcTopArgs (by decide) hTI
  have hcTopDone:=cached_callResult radix 3 4 n k K L R x y B top hcTop
  have hTopEnd : kBase k B+k*(2*(k+1))=kBottom k B := by unfold kBottom;ring
  rw [hTopEnd] at hTM
  have fTopKernel : Frame (kBase k B) (kBottom k B) topArgs topDone :=
    ⟨hTM,fun i hi=>hTI i (by omega),hTR⟩
  have fTop : Frame (kBase k B) (kBottom k B) first topDone :=
    (prepared_frame radix 2 3 _ _ kTopAssignments first (Or.inr (Or.inl rfl))).trans fTopKernel
  let bottomArgs:=prepared radix 4 5 kBottomAssignments topDone
  have hBottomArgs : execute (augmentationProgram radix) 3 topDone=some bottomArgs := by
    simpa [bottomArgs,kBottomAssignments] using setup_execution radix 4 5 kBottomAssignments (by decide) rfl
      topDone (callResult_pc radix 3 4 top)
  have hcBottomArgs:=cached_prepared radix 4 5 n k K L R x y B topDone hcTopDone
    kBottomAssignments (Or.inr (Or.inl rfl))
  obtain ⟨b0,b1⟩:=kBottom_arguments radix n k K L R x y B topDone hcTopDone
  let bottomStart : MachineState:={bottomArgs with pc:=0}
  obtain ⟨tb,bottom,hBottom⟩:=NLAComplexUnitLastRowRoot.unitRowProgram_correct
    k (kBottom k B) bottomStart rfl b0 b1
  let final:=callResult radix 5 6 bottom
  have hBottomRun : execute (augmentationProgram radix) (tb+1) bottomArgs=some final :=
    execute_call radix 5 6 (NLAComplexUnitLastRowProgram.unitRowProgram 0) (by decide) rfl
      bottomArgs bottom (prepared_pc radix 4 5 kBottomAssignments topDone) tb
      hBottom.execution hBottom.halted
  have hcBottom : Cached n k K L R x y B bottom :=
    cached_transfer n k K L R x y B 49600 bottomArgs bottom hcBottomArgs (by decide) hBottom.indices
  have hcFinal:=cached_callResult radix 5 6 n k K L R x y B bottom hcBottom
  have fBottomKernel : Frame (kBottom k B) (lBase k B) bottomArgs final := by
    refine ⟨?_,fun i hi=>hBottom.indices i (by omega),hBottom.reals⟩
    intro z hz
    exact hBottom.memory z (by simpa only [lBase] using hz)
  have fBottom : Frame (kBottom k B) (lBase k B) topDone final :=
    (prepared_frame radix 4 5 _ _ kBottomAssignments topDone (Or.inr (Or.inr (Or.inl rfl)))).trans fBottomKernel
  have fZT : Frame B (kBottom k B) s topDone :=
    fZero.join fTop hOrder.1 hOrder.2.1
  have hA : execute (augmentationProgram radix) ((setupAssignments.length+1)+(tz+1)) s=some first := by
    rw [execute_add,hSetup,Option.bind_some,hZero]
  have hT : execute (augmentationProgram radix) (6+(tt+1)) first=some topDone := by
    rw [execute_add,hTopArgs,Option.bind_some,hTop]
  have hBT : execute (augmentationProgram radix) (3+(tb+1)) topDone=some final := by
    rw [execute_add,hBottomArgs,Option.bind_some,hBottomRun]
  refine ⟨((setupAssignments.length+1)+(tz+1))+((6+(tt+1))+(3+(tb+1))),final,?_,
    callResult_pc radix 5 6 bottom,hcFinal,?_,?_,?_,?_,
    fZT.join fBottom (by omega) hOrder.2.2.1,?_⟩
  · rw [execute_add,hA,Option.bind_some,execute_add,hT,Option.bind_some,hBT]
  · intro i hi j hj
    have hr:=Nat.mul_le_mul_right (k+1) (show i+1 ≤ k by omega)
    have hflat : i*(k+1)+j < k*(k+1) := by nlinarith only [hr,hj]
    rw [fBottom.read_before (kBase k B) (k*(k+1)) (i*(k+1)+j)
      (by unfold kBottom;omega) hflat]
    rw [show topDone.memory=top.memory from callResult_memory radix 3 4 top]
    have ht:=hTE i hi j hj
    have ht' : readComplex top.memory (kBase k B) (i*(k+1)+j)=
        readComplex first.memory K (i*k+j) := by
      simpa only [topStart,topArgs,prepared_memory] using ht
    have hrk:=Nat.mul_le_mul_right k (show i+1 ≤ k by omega)
    exact ht'.trans (fZero.read_before K (k*k) (i*k+j) (by nlinarith only [hKs])
      (by nlinarith only [hrk,hj]))
  · intro i hi
    have hr:=Nat.mul_le_mul_right (k+1) (show i+1 ≤ k by omega)
    rw [fBottom.read_before (kBase k B) (k*(k+1)) (i*(k+1)+k)
      (by unfold kBottom;omega) (by nlinarith only [hr])]
    rw [show topDone.memory=top.memory from callResult_memory radix 3 4 top]
    have ht:=hTT i hi
    have ht' : readComplex top.memory (kBase k B) (i*(k+1)+k)=readComplex first.memory B i := by
      simpa only [topStart,topArgs,prepared_memory] using ht
    rw [ht']
    rw [show first.memory=zeroed.memory from callResult_memory radix 1 2 zeroed]
    apply Complex.ext
    · exact hWords (2*i) (by omega)
    · change zeroed.memory (B+2*i+1)=0
      simpa only [Nat.add_assoc] using hWords (2*i+1) (by omega)
  · intro j hj
    rw [show final.memory=bottom.memory from callResult_memory radix 5 6 bottom]
    exact hBottom.zeros j hj
  · rw [show final.memory=bottom.memory from callResult_memory radix 5 6 bottom]
    exact hBottom.last
  · have hBC:=hBottom.clock
    simp only [setupAssignments,List.length_cons,List.length_nil] 
    omega

end NLAReferenceCauchyPencilAugmentationK
