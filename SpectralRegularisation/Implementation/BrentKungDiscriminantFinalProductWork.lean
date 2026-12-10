module

public import SpectralRegularisation.Implementation.BrentKungDiscriminantSquareWork

@[expose] public section
noncomputable section
set_option maxRecDepth 10000
namespace NLABrentKungDiscriminantFinalProduct
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungDiscriminantProgram NLABrentKungDiscriminantSetup
  NLABrentKungDiscriminantProductCalls NLABrentKungDiscriminantProductLayout

/-- Two actual padding copies, a concrete final multiplication and the return
produce g1*g2². The caller establishes these local tables by the preceding
resultant and square executions; no output polynomial is a runtime input. -/
theorem final_product_phase (backend : UniformBackend) (a b abase bbase base : ℕ) (g1 g2 : Polynomial ℂ)
 (hG1 : g1.degree<(a:WithBot ℕ))
 (hSquare : (g2*g2).degree<(paddingCount a b:WithBot ℕ)) (hABefore : abase+2*a≤base)
 (initial : MachineState) (hpc : initial.pc=address backend 7 13)
 (layout : Layout 7 a b abase bbase base initial)
 (hAWords : ∀ i<a,readComplex initial.memory abase i=g1.coeff i)
 (hSquareWords : ∀ i<paddingCount a b,readComplex initial.memory (base+4*paddingCount a b) i=(g2*g2).coeff i) :
 let count:=paddingCount a b
 ∃ ticks final,execute (discriminantProgram backend 7) ticks initial=some final ∧
 final.pc=address backend 7 20 ∧ Halted (discriminantProgram backend 7) final ∧
 final.indices 0=2*count-1 ∧ final.indices 16=squareEnd 7 count base+2*count ∧
 final.indices 17=productEnd 7 count base ∧
 (∀ i<2*count-1,readComplex final.memory (final.indices 16) i=(g1*g2^2).coeff i) ∧
 (g1*g2^2).degree<((2*count-1:ℕ):WithBot ℕ) ∧
 (∀ x,x<base ∨ productEnd 7 count base≤x → final.memory x=initial.memory x) ∧
 (∀ r,34532≤r → final.indices r=initial.indices r) ∧
 (∀ r,70≤r → final.registers r=initial.registers r) ∧
 ticks≤NLAToomRootExecution.rootClock 128 count+38*count+90 := by
 let count:=paddingCount a b
 have hCount : 0<count := by dsimp [count,paddingCount];omega
 have hACount : a≤count := by dsimp [count,paddingCount];omega
 have hG1Full : g1.degree<(count:WithBot ℕ):=hG1.trans_le (by exact_mod_cast hACount)
 let aArgs:=prepared backend 7 13 14 firstPadAssignments initial
 have hAArgsRun:=setup_execution backend 7 13 14 firstPadAssignments (by decide) rfl initial hpc
 have hAArgsMem : aArgs.memory=initial.memory:=prepared_memory _ _ _ _ _ _
 obtain ⟨hAN,hAM,hAS,hAD⟩:=first_pad_values backend 7 a b abase bbase base initial layout
 obtain ⟨ta,aPad,hAPadRun,hAPadPc,hAPadWords,hAPadMem,hAPadI,hAPadR,hAPadCost⟩:=
   pad_trace backend 14 15 count a abase (base+2*count) (Or.inr (Or.inl ⟨rfl,rfl⟩)) g1 hG1 hACount
     (Or.inr (Or.inr (by omega))) aArgs rfl hAN hAM hAS hAD
     (by simpa only [hAArgsMem] using hAWords)
 have hAArgsLayout : Layout 7 a b abase bbase base aArgs :=
   layout_of_frame _ _ _ _ _ _ _ _ layout (fun r lo hu=>prepared_index backend 7 13 14 r firstPadAssignments initial
     (by simp [firstPadAssignments,NLANaturalIndexCode.destination];omega))
 have hAPadLayout : Layout 7 a b abase bbase base aPad :=
   layout_of_frame _ _ _ _ _ _ _ _ hAArgsLayout (fun r lo hu=>hAPadI r (by omega))
 have hSquareAfterA : ∀ i<count,readComplex aPad.memory (base+4*count) i=(g2*g2).coeff i := by
   intro i hi
   have h0:=hAPadMem (base+4*count+2*i) (Or.inr (by omega))
   have h1:=hAPadMem (base+4*count+2*i+1) (Or.inr (by omega))
   exact (NLAPolynomialPadCopy.readComplex_congr (base+4*count) i h0 h1).trans
     (by simpa only [hAArgsMem] using hSquareWords i hi)
 let sArgs:=prepared backend 7 15 16 squarePadAssignments aPad
 have hSArgsRun:=setup_execution backend 7 15 16 squarePadAssignments (by decide) rfl aPad hAPadPc
 have hSArgsMem : sArgs.memory=aPad.memory:=prepared_memory _ _ _ _ _ _
 obtain ⟨hSN,hSM,hSS,hSD⟩:=square_pad_values backend 7 a b abase bbase base aPad hAPadLayout
 have hSquareBefore : base+4*count+2*count≤squareEnd 7 count base := by dsimp [squareEnd,scratchWords];omega
 obtain ⟨ts,sPad,hSPadRun,hSPadPc,hSPadWords,hSPadMem,hSPadI,hSPadR,hSPadCost⟩:=
   pad_trace backend 16 17 count count (base+4*count) (squareEnd 7 count base)
     (Or.inr (Or.inr ⟨rfl,rfl⟩)) (g2*g2) hSquare le_rfl (Or.inr (Or.inr hSquareBefore))
     sArgs rfl hSN hSM hSS hSD (by simpa only [hSArgsMem] using hSquareAfterA)
 have hSArgsLayout : Layout 7 a b abase bbase base sArgs :=
   layout_of_frame _ _ _ _ _ _ _ _ hAPadLayout (fun r lo hu=>prepared_index backend 7 15 16 r squarePadAssignments aPad
     (by simp [squarePadAssignments,NLANaturalIndexCode.destination];omega))
 have hSPadLayout : Layout 7 a b abase bbase base sPad :=
   layout_of_frame _ _ _ _ _ _ _ _ hSArgsLayout (fun r lo hu=>hSPadI r (by omega))
 have hAAfterS : ∀ i<count,readComplex sPad.memory (base+2*count) i=g1.coeff i := by
   intro i hi
   have h0:=hSPadMem (base+2*count+2*i) (Or.inl (by dsimp [squareEnd,scratchWords];omega))
   have h1:=hSPadMem (base+2*count+2*i+1) (Or.inl (by dsimp [squareEnd,scratchWords];omega))
   exact (NLAPolynomialPadCopy.readComplex_congr (base+2*count) i h0 h1).trans
     (by simpa only [hSArgsMem] using hAPadWords i hi)
 let pArgs:=prepared backend 7 17 18 productAssignments sPad
 have hPArgsRun:=setup_execution backend 7 17 18 productAssignments (by decide) rfl sPad hSPadPc
 have hPArgsMem : pArgs.memory=sPad.memory:=prepared_memory _ _ _ _ _ _
 obtain ⟨hPN,hPL,hPR,hPO,hPS⟩:=product_values backend 7 a b abase bbase base sPad hSPadLayout
 obtain ⟨tm,product,hProductRun,hProductPc,hProductWords,hProductMem,hProductI,hProductR,hProductCost⟩:=
   product_trace backend 18 19 count (base+2*count) (squareEnd 7 count base)
     (squareEnd 7 count base+2*count) (Or.inr ⟨rfl,rfl⟩) hCount g1 (g2*g2) hG1Full hSquare
     (by dsimp [squareEnd,scratchWords];omega) (by omega) pArgs rfl hPN hPL hPR hPO
     (by
       change (prepared backend 7 17 18 productAssignments sPad).indices 18=squareEnd 7 count base+2*count+4*count
       rw [hPS];dsimp [count];omega)
     (by simpa only [hPArgsMem] using hAAfterS) (by simpa only [hPArgsMem] using hSPadWords)
 have hPArgsLayout : Layout 7 a b abase bbase base pArgs :=
   layout_of_frame _ _ _ _ _ _ _ _ hSPadLayout (fun r lo hu=>prepared_index backend 7 17 18 r productAssignments sPad
     (by simp [productAssignments,NLANaturalIndexCode.destination];omega))
 have hProductLayout : Layout 7 a b abase bbase base product :=
   layout_of_frame _ _ _ _ _ _ _ _ hPArgsLayout (fun r lo hu=>hProductI r (by omega))
 let final:=prepared backend 7 19 20 returnAssignments product
 have hReturnRun:=setup_execution backend 7 19 20 returnAssignments (by decide) rfl product hProductPc
 have hReturnMem : final.memory=product.memory:=prepared_memory _ _ _ _ _ _
 obtain ⟨hRetN,hRetO,hRetE⟩:=NLABrentKungDiscriminantProductLayout.return_values backend 7 a b abase bbase base product hProductLayout
 have hMem : ∀ x,x<base ∨ productEnd 7 count base≤x → final.memory x=initial.memory x := by
   intro x hx
   have hAW : x<base+2*count ∨ base+2*count+2*count≤x := by
     rcases hx with h|h
     · exact Or.inl (by omega)
     · exact Or.inr (by dsimp [productEnd,squareEnd,scratchWords] at h;omega)
   have hSW : x<squareEnd 7 count base ∨ squareEnd 7 count base+2*count≤x := by
     rcases hx with h|h
     · exact Or.inl (by dsimp [squareEnd,scratchWords];omega)
     · exact Or.inr (by dsimp [productEnd] at h;omega)
   have hPW : x<squareEnd 7 count base+2*count ∨ squareEnd 7 count base+2*count+4*count+67*128*count≤x := by
     rcases hx with h|h
     · exact Or.inl (by dsimp [squareEnd,scratchWords];omega)
     · exact Or.inr (by dsimp [productEnd,scratchWords] at h;omega)
   exact (congrFun hReturnMem x).trans ((hProductMem x hPW).trans ((congrFun hPArgsMem x).trans
     ((hSPadMem x hSW).trans ((congrFun hSArgsMem x).trans ((hAPadMem x hAW).trans (congrFun hAArgsMem x))))))
 refine ⟨(firstPadAssignments.length+1)+ta+(squarePadAssignments.length+1)+ts+
   (productAssignments.length+1)+tm+(returnAssignments.length+1),final,?_,rfl,root_halted backend 7 final rfl,
   hRetN,hRetO,hRetE,?_,?_,hMem,?_,?_,?_⟩
 · rw [execute_add,execute_add,execute_add,execute_add,execute_add,execute_add,hAArgsRun,Option.bind_some,
     hAPadRun,Option.bind_some,hSArgsRun,Option.bind_some,hSPadRun,Option.bind_some,hPArgsRun,Option.bind_some,
     hProductRun,Option.bind_some,hReturnRun]
 · intro i hi
   change readComplex final.memory (final.indices 16) i=(g1*g2^2).coeff i
   rw [hRetO]
   simpa only [hReturnMem,pow_two] using hProductWords i hi
 · simpa only [NLABrentKungModularProductProgram.productCount,pow_two] using
     NLABrentKungModularProductSetup.product_support count g1 (g2*g2) hG1Full hSquare
 · intro r hr
   calc
    final.indices r=product.indices r:=prepared_index backend 7 19 20 r returnAssignments product
      (by simp [returnAssignments,NLANaturalIndexCode.destination];omega)
    _=pArgs.indices r:=hProductI r (by omega)
    _=sPad.indices r:=prepared_index backend 7 17 18 r productAssignments sPad
      (by simp [productAssignments,NLANaturalIndexCode.destination];omega)
    _=sArgs.indices r:=hSPadI r (by omega)
    _=aPad.indices r:=prepared_index backend 7 15 16 r squarePadAssignments aPad
      (by simp [squarePadAssignments,NLANaturalIndexCode.destination];omega)
    _=aArgs.indices r:=hAPadI r (by omega)
    _=initial.indices r:=prepared_index backend 7 13 14 r firstPadAssignments initial
      (by simp [firstPadAssignments,NLANaturalIndexCode.destination];omega)
 · intro r hr
   calc
    final.registers r=product.registers r:=congrFun (prepared_registers backend 7 19 20 returnAssignments product) r
    _=pArgs.registers r:=hProductR r (by omega)
    _=sPad.registers r:=congrFun (prepared_registers backend 7 17 18 productAssignments sPad) r
    _=sArgs.registers r:=hSPadR r (by omega)
    _=aPad.registers r:=congrFun (prepared_registers backend 7 15 16 squarePadAssignments aPad) r
    _=aArgs.registers r:=hAPadR r (by omega)
    _=initial.registers r:=congrFun (prepared_registers backend 7 13 14 firstPadAssignments initial) r
 · change (4+1)+ta+(4+1)+ts+(5+1)+tm+(3+1)≤NLAToomRootExecution.rootClock 128 count+38*count+90
   omega

end NLABrentKungDiscriminantFinalProduct
