module

public import SpectralRegularisation.Implementation.BrentKungDiscriminantProductLayoutWork

@[expose] public section
noncomputable section
namespace NLABrentKungDiscriminantSquare
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungDiscriminantProgram NLABrentKungDiscriminantSetup
  NLABrentKungDiscriminantProductCalls NLABrentKungDiscriminantProductLayout

theorem square_degree_lt_padding (a b : ℕ) (g : Polynomial ℂ) (hg : g.degree<(b:WithBot ℕ)) :
 (g*g).degree<(paddingCount a b:WithBot ℕ) := by
 by_cases hz : g=0
 · simp only [hz,zero_mul,degree_zero]
   exact WithBot.bot_lt_coe _
 · apply (natDegree_lt_iff_degree_lt (mul_ne_zero hz hz)).mp
   rw [natDegree_mul hz hz]
   have hd:=(natDegree_lt_iff_degree_lt hz).mpr hg
   dsimp [paddingCount];omega

/-- The complete first product phase derives its padding layout from the two
returned resultant arrays, executes the copy and square, and retains g1. -/
theorem square_phase (backend : UniformBackend) (a b abase bbase base : ℕ) (g1 g2 : Polynomial ℂ)
 (hG2 : g2.degree<(b:WithBot ℕ))
 (hABefore : abase+2*a≤base) (hBBefore : bbase+2*b≤base)
 (initial : MachineState) (hpc : initial.pc=address backend 7 9)
 (hA : initial.indices 34510=a) (hABase : initial.indices 34511=abase)
 (hB : initial.indices 0=b) (hBBase : initial.indices 16=bbase) (hFront : initial.indices 17=base)
 (hAWords : ∀ i<a,readComplex initial.memory abase i=g1.coeff i)
 (hBWords : ∀ i<b,readComplex initial.memory bbase i=g2.coeff i) :
 let count:=paddingCount a b
 ∃ ticks final,execute (discriminantProgram backend 7) ticks initial=some final ∧
 final.pc=address backend 7 13 ∧ Layout 7 a b abase bbase base final ∧
 (∀ i<2*count-1,readComplex final.memory (base+4*count) i=(g2*g2).coeff i) ∧
 (g2*g2).degree<(count:WithBot ℕ) ∧
 (∀ i<a,readComplex final.memory abase i=g1.coeff i) ∧
 (∀ x,x<base ∨ squareEnd 7 count base≤x → final.memory x=initial.memory x) ∧
 (∀ r,34532≤r → final.indices r=initial.indices r) ∧
 (∀ r,70≤r → final.registers r=initial.registers r) ∧
 ticks≤NLAToomRootExecution.rootClock 128 count+19*count+70 := by
 let count:=paddingCount a b
 have hCount : 0<count := by dsimp [count,paddingCount];omega
 have hBCount : b≤count := by dsimp [count,paddingCount];omega
 have hDegree : g2.degree<(count:WithBot ℕ) :=
   lt_of_lt_of_le hG2 (by exact_mod_cast hBCount)
 let args:=prepared backend 7 9 10 (productLayoutAssignments 7) initial
 have hArgsRun:=setup_execution backend 7 9 10 (productLayoutAssignments 7) (by decide) rfl initial hpc
 have hArgsMem : args.memory=initial.memory:=prepared_memory _ _ _ _ _ _
 obtain ⟨hLayout,hP,hM,hS,hD⟩:=layout_values backend 7 a b abase bbase base initial hA hABase hB hBBase hFront
 obtain ⟨tp,padded,hPadRun,hPadPc,hPadWords,hPadMem,hPadI,hPadR,hPadCost⟩:=
   pad_trace backend 10 11 count b bbase base (Or.inl ⟨rfl,rfl⟩) g2 hG2 hBCount
     (Or.inr (Or.inr hBBefore)) args rfl hP hM hS hD
     (by simpa only [hArgsMem] using hBWords)
 have hPadLayout : Layout 7 a b abase bbase base padded :=
   layout_of_frame _ _ _ _ _ _ _ _ hLayout (fun r lo hu=>hPadI r (by omega))
 let sqArgs:=prepared backend 7 11 12 squareAssignments padded
 have hSqRun:=setup_execution backend 7 11 12 squareAssignments (by decide) rfl padded hPadPc
 have hSqMem : sqArgs.memory=padded.memory:=prepared_memory _ _ _ _ _ _
 obtain ⟨hPC,hPL,hPR,hPO,hPS⟩:=square_values backend 7 a b abase bbase base padded hPadLayout
 obtain ⟨tm,final,hMulRun,hMulPc,hMulWords,hMulMem,hMulI,hMulR,hMulCost⟩:=
   product_trace backend 12 13 count base base (base+4*count) (Or.inl ⟨rfl,rfl⟩)
     hCount g2 g2 hDegree hDegree (by omega) (by omega) sqArgs rfl hPC hPL hPR hPO
     (by
       change (prepared backend 7 11 12 squareAssignments padded).indices 18=base+4*count+4*count
       rw [hPS]
       dsimp [count];omega)
     (by simpa only [hSqMem] using hPadWords) (by simpa only [hSqMem] using hPadWords)
 have hSqLayout : Layout 7 a b abase bbase base sqArgs :=
   layout_of_frame _ _ _ _ _ _ _ _ hPadLayout (fun r lo hu=>prepared_index backend 7 11 12 r squareAssignments padded
     (by simp [squareAssignments,NLANaturalIndexCode.destination];omega))
 have hFinalLayout : Layout 7 a b abase bbase base final :=
   layout_of_frame _ _ _ _ _ _ _ _ hSqLayout (fun r lo hu=>hMulI r (by omega))
 have hMem : ∀ x,x<base ∨ squareEnd 7 count base≤x → final.memory x=initial.memory x := by
   intro x hx
   have hWindow : x<base+4*count ∨ base+4*count+4*count+67*128*count≤x := by
     rcases hx with h | h
     · exact Or.inl (by omega)
     · exact Or.inr (by dsimp [squareEnd,scratchWords] at h;omega)
   have hPadWindow : x<base ∨ base+2*count≤x := by
     rcases hx with h | h
     · exact Or.inl h
     · exact Or.inr (by dsimp [squareEnd,scratchWords] at h;omega)
   have hM:=hMulMem x hWindow
   have hP:=hPadMem x hPadWindow
   exact hM.trans ((congrFun hSqMem x).trans (hP.trans (congrFun hArgsMem x)))
 refine ⟨(productLayoutAssignments 7).length+1+tp+(squareAssignments.length+1)+tm,final,?_,hMulPc,
   hFinalLayout,hMulWords,square_degree_lt_padding a b g2 hG2,?_,hMem,?_,?_,?_⟩
 · rw [execute_add,execute_add,execute_add,hArgsRun,Option.bind_some,hPadRun,Option.bind_some,
     hSqRun,Option.bind_some,hMulRun]
 · intro i hi
   exact (NLAPolynomialPadCopy.readComplex_congr abase i
     (hMem _ (Or.inl (by omega))) (hMem _ (Or.inl (by omega)))).trans (hAWords i hi)
 · intro r hr
   exact (hMulI r (by omega)).trans ((prepared_index backend 7 11 12 r squareAssignments padded
     (by simp [squareAssignments,NLANaturalIndexCode.destination];omega)).trans
       ((hPadI r (by omega)).trans (prepared_index backend 7 9 10 r (productLayoutAssignments 7) initial
         (by simp [productLayoutAssignments,NLANaturalIndexCode.destination];omega))))
 · intro r hr
   exact (hMulR r (by omega)).trans ((congrFun (prepared_registers backend 7 11 12 squareAssignments padded) r).trans
     ((hPadR r (by omega)).trans (congrFun (prepared_registers backend 7 9 10 (productLayoutAssignments 7) initial) r)))
 · change 27+1+tp+(5+1)+tm≤NLAToomRootExecution.rootClock 128 count+19*count+70
   omega

end NLABrentKungDiscriminantSquare
