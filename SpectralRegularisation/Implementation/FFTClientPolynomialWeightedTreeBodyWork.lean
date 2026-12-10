module

/- Attributed source port of PolynomialWeightedTreeBodyWork; original pinned source SHA256 5b5d1649697bb828c72f19861beec1ea3116895293c076c434f63640d76829bd. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialWeightedTreeCallsWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialWeightedTreeBody
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientPolynomialWeightedTreeProgram NLAFFTClientPolynomialWeightedTreeSetup
open NLAFFTClientPolynomialWeightedTreeCalls NLAFFTClientPolynomialWeightedTreeInvariant
open NLAPolynomialProductTreeLayout NLAPolynomialProductTreeAlgebra
open NLAPolynomialInterpolationTreeAlgebra

set_option maxHeartbeats 2000000

def bodyClock (k K h : ℕ) : ℕ := 3*nodeCount K (h+1)+
  nodeCount K (h+1)*(NLAFFTClientPolynomialInterpolationLevelProgram.rowClock k (coefficientCapacity h)+13)+47

theorem body_execution (initial s : MachineState) (k m K source weightsSource B h : ℕ)
    (points weights : ℕ→ℂ) (hk : 32≤k) (hh : h<K) (hpc : s.pc=address k 6)
    (hInv : TreeInvariant initial k m K source weightsSource B points weights h s) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 11 ∧
      ticks≤bodyClock k K h ∧ (rootProgram k)[final.pc]?=some (.indexAdd 3112 3112 3108 (address k 5)) ∧
      final.indices 3112=h ∧ final.indices 3105=K ∧ final.indices 3108=1 ∧
      TreeInvariant initial k m K source weightsSource B points weights (h+1)
        (countedLoopBump final 3112 3108 (address k 5)) := by
  let D := 67*k+4
  let E := weightedBase k B K
  let P := coefficientCapacity h
  let M := nodeCount K (h+1)
  let halfArgs := prepared k 6 7 halfAssignments s
  have heHalf : execute (rootProgram k) 3 s=some halfArgs :=
    setup_execution k 6 7 halfAssignments (by decide) rfl s hpc
  have hHalf : halfArgs.indices 64=2*M :=
    (half_values {s with pc := 0}).trans (hInv.nodes.trans (nodeCount_succ K h hh))
  obtain ⟨quotient,heQuotient,hpQuotient,hM,hmQuotient,hrQuotient,hiQuotient⟩ :=
    quotient_execution k M halfArgs rfl hHalf
  have hQuotHigh (r : ℕ) (hr : 3100≤r) : quotient.indices r=s.indices r :=
    (hiQuotient r (by omega) (by omega) (by omega) (by omega)).trans
      (setup_index k 6 7 r halfAssignments s (by simp [halfAssignments,NLANaturalIndexCode.destination];omega))
  let args := prepared k 8 9 parentAssignments quotient
  have heArgs : execute (rootProgram k) 16 quotient=some args :=
    setup_execution k 8 9 parentAssignments (by decide) rfl quotient hpQuotient
  obtain ⟨hArgM,hArgP,hArgW,hArgProduct,hArgOutput,hArgWStride,hArgPStride,hArgNextP,hArgNextWStride,
      hArgOStride,hArgNextPStride,hArgNextProduct⟩ := parent_values {quotient with pc := 0}
  change args.indices 3121=quotient.indices 3114+quotient.indices 3114-quotient.indices 3108 at hArgNextP
  change args.indices 3122=quotient.indices 3107*(quotient.indices 3114+quotient.indices 3114-quotient.indices 3108) at hArgNextWStride
  change args.indices 3007=quotient.indices 3107*(quotient.indices 3114+quotient.indices 3114-quotient.indices 3108) at hArgOStride
  change args.indices 3123=quotient.indices 3106*(quotient.indices 3114+quotient.indices 3114-quotient.indices 3108) at hArgNextPStride
  change args.indices 3124=quotient.indices 3115+quotient.indices 3113*quotient.indices 3117 at hArgNextProduct
  have hArgHigh (r : ℕ) (hr : 3100≤r) (h21 : r≠3121) (h22 : r≠3122) (h23 : r≠3123) (h24 : r≠3124) :
      args.indices r=s.indices r :=
    (setup_index k 8 9 r parentAssignments quotient
      (by simp [parentAssignments,NLANaturalIndexCode.destination];omega)).trans (hQuotHigh r hr)
  have hMArgs : args.indices 3000=M := hArgM.trans hM
  have hPArgs : args.indices 3001=P := hArgP.trans ((hQuotHigh 3114 (by decide)).trans hInv.capacity)
  have hWArgs : args.indices 3002=levelBase E (2*D) K h :=
    hArgW.trans ((hQuotHigh 3116 (by decide)).trans hInv.weightedCursor)
  have hProductArgs : args.indices 3003=levelBase B D K h :=
    hArgProduct.trans ((hQuotHigh 3115 (by decide)).trans hInv.productCursor)
  have hOutputArgs : args.indices 3004=levelBase E (2*D) K (h+1) :=
    hArgOutput.trans ((hQuotHigh 3120 (by decide)).trans hInv.nextWeightedCursor)
  have hWStrideArgs : args.indices 3005=(2*D)*P :=
    hArgWStride.trans ((hQuotHigh 3118 (by decide)).trans hInv.weightedStride)
  have hPStrideArgs : args.indices 3006=D*P :=
    hArgPStride.trans ((hQuotHigh 3117 (by decide)).trans hInv.productStride)
  have hQuotP : quotient.indices 3114=P := (hQuotHigh 3114 (by decide)).trans hInv.capacity
  have hQuotOne : quotient.indices 3108=1 := (hQuotHigh 3108 (by decide)).trans hInv.fixed.one
  have hQuotD : quotient.indices 3106=D := (hQuotHigh 3106 (by decide)).trans hInv.fixed.scale
  have hQuotWD : quotient.indices 3107=2*D := (hQuotHigh 3107 (by decide)).trans hInv.fixed.weightedScale
  have hSub : quotient.indices 3114+quotient.indices 3114-quotient.indices 3108=coefficientCapacity (h+1) := by
    rw [hQuotP,hQuotOne]
    simpa only [two_mul] using (coefficientCapacity_succ h).symm
  have hNextP : args.indices 3121=coefficientCapacity (h+1) := hArgNextP.trans hSub
  have hNextWStride : args.indices 3122=(2*D)*coefficientCapacity (h+1) :=
    hArgNextWStride.trans (congrArg₂ (fun x y : ℕ => x*y) hQuotWD hSub)
  have hOStrideArgs : args.indices 3007=(2*D)*coefficientCapacity (h+1) :=
    hArgOStride.trans (congrArg₂ (fun x y : ℕ => x*y) hQuotWD hSub)
  have hNextPStride : args.indices 3123=D*coefficientCapacity (h+1) :=
    hArgNextPStride.trans (congrArg₂ (fun x y : ℕ => x*y) hQuotD hSub)
  have hNextProduct : args.indices 3124=levelBase B D K (h+1) :=
    (hArgNextProduct.trans (congrArg₂ (fun x y : ℕ => x+y)
      ((hQuotHigh 3115 (by decide)).trans hInv.productCursor)
      (congrArg₂ (fun x y : ℕ => x*y) ((hQuotHigh 3113 (by decide)).trans hInv.nodes)
        ((hQuotHigh 3117 (by decide)).trans hInv.productStride)))).trans (levelBase_succ B D K h).symm
  have hArgsMemory : args.memory=s.memory :=
    (setup_memory k 8 9 parentAssignments quotient).trans (hmQuotient.trans (setup_memory k 6 7 halfAssignments s))
  have hD : 2≤D := by dsimp only [D];omega
  have hP : 0<P := Nat.succ_pos _
  have hNextCapacity : P≤coefficientCapacity (h+1) := by
    rw [coefficientCapacity_succ]
    change P≤2*P-1
    omega
  have hWBefore : levelBase E (2*D) K h+2*M*((2*D)*P)≤levelBase E (2*D) K (h+1) :=
    le_of_eq (parent_inputs_end E (2*D) K h hh)
  have hEBase : B≤E := weightedBase_ge_productBase k B K
  have hEOut : E≤levelBase E (2*D) K (h+1) := by
    have hh := levelBase_monotone E (2*D) K (show 0≤h+1 by omega)
    simpa only [levelBase_zero] using hh
  have hPBefore : levelBase B D K h+2*M*(D*P)≤levelBase E (2*D) K (h+1) := by
    rw [parent_inputs_end B D K h hh]
    exact (levelBase_monotone B D K (show h+1≤K+1 by omega)).trans hEOut
  have hWWords : ∀ i<2*M, ∀ c<P, readComplex args.memory (levelBase E (2*D) K h+i*((2*D)*P)) c=
      (weightedNode m points weights h i).coeff c := by
    intro i hi c hc
    rw [hArgsMemory]
    exact hInv.weightedCoefficients h le_rfl i (by rw [nodeCount_succ K h hh];exact hi) c hc
  have hPWords : ∀ i<2*M, ∀ c<P, readComplex args.memory (levelBase B D K h+i*(D*P)) c=
      (nodePolynomial m points h i).coeff c := by
    intro i hi c hc
    rw [hArgsMemory]
    exact hInv.productCoefficients h (by omega) i (by rw [nodeCount_succ K h hh];exact hi) c hc
  obtain ⟨tp,products,heProducts,hpProducts,htProducts,hCount,hRows,hmProducts,hiProducts,hrProducts⟩ :=
    parent_execution k m h M (levelBase E (2*D) K h) (levelBase B D K h) (levelBase E (2*D) K (h+1))
      ((2*D)*P) (D*P) ((2*D)*coefficientCapacity (h+1)) hk points weights
      (Nat.mul_le_mul_right P (by omega)) (Nat.mul_le_mul_right P hD)
      (by simpa [NLAFFTClientPolynomialInterpolationLevelProgram.rowExtent,D,Nat.add_comm,Nat.mul_assoc] using
        Nat.mul_le_mul_left (2*D) hNextCapacity) hWBefore hPBefore args rfl
      hMArgs hPArgs hWArgs hProductArgs hOutputArgs hWStrideArgs hPStrideArgs hOStrideArgs hWWords hPWords
  rw [hArgsMemory] at hmProducts
  have hProductsHigh (r : ℕ) (hr : 3100≤r) (h21 : r≠3121) (h22 : r≠3122) (h23 : r≠3123) (h24 : r≠3124) :
      products.indices r=s.indices r := (hiProducts r (by omega)).trans (hArgHigh r hr h21 h22 h23 h24)
  have hProductsNextP : products.indices 3121=coefficientCapacity (h+1) := (hiProducts 3121 (by decide)).trans hNextP
  have hProductsNextWStride : products.indices 3122=(2*D)*coefficientCapacity (h+1) := (hiProducts 3122 (by decide)).trans hNextWStride
  have hProductsNextPStride : products.indices 3123=D*coefficientCapacity (h+1) := (hiProducts 3123 (by decide)).trans hNextPStride
  have hProductsNextProduct : products.indices 3124=levelBase B D K (h+1) := (hiProducts 3124 (by decide)).trans hNextProduct
  let final := prepared k 10 11 advanceAssignments products
  have heAdvance : execute (rootProgram k) 10 products=some final :=
    setup_execution k 10 11 advanceAssignments (by decide) rfl products hpProducts
  obtain ⟨hFinalNodes,hFinalP,hFinalProduct,hFinalWeighted,hFinalPStride,hFinalWStride,hFinalNext⟩ :=
    advance_values {products with pc := 0}
  change final.indices 3120=products.indices 3120+products.indices 3008*products.indices 3122 at hFinalNext
  have hFixedArgs : FixedData k m K source weightsSource B args :=
    FixedData.transfer k m K source weightsSource B s args hInv.fixed (by
      intro r hr
      exact hArgHigh r (fixedSlots_high r hr) (by simp [fixedSlots] at hr;omega)
        (by simp [fixedSlots] at hr;omega) (by simp [fixedSlots] at hr;omega) (by simp [fixedSlots] at hr;omega))
  have hFixedProducts : FixedData k m K source weightsSource B products :=
    FixedData.transfer k m K source weightsSource B args products hFixedArgs
      (by intro r hr;exact hiProducts r (by have hh := fixedSlots_high r hr;omega))
  have hFixed : FixedData k m K source weightsSource B final :=
    FixedData.transfer k m K source weightsSource B products final hFixedProducts
      (setup_fixed_frame k 10 11 advanceAssignments products (Or.inr (Or.inr (Or.inr rfl))))
  have hCounter : final.indices 3112=h :=
    (setup_index k 10 11 3112 advanceAssignments products (by simp [advanceAssignments,NLANaturalIndexCode.destination])).trans
      ((hProductsHigh 3112 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hInv.level)
  have hFinalW : final.indices 3116=levelBase E (2*D) K (h+1) :=
    hFinalWeighted.trans ((hProductsHigh 3120 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hInv.nextWeightedCursor)
  have hFinalNext' : final.indices 3120=levelBase E (2*D) K (h+2) :=
    (hFinalNext.trans (congrArg₂ (fun x y : ℕ => x+y)
      ((hProductsHigh 3120 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hInv.nextWeightedCursor)
      (congrArg₂ (fun x y : ℕ => x*y) hCount hProductsNextWStride))).trans (levelBase_succ E (2*D) K (h+1)).symm
  have hEnd : levelBase E (2*D) K (h+1)+M*((2*D)*coefficientCapacity (h+1))=levelBase E (2*D) K (h+2) :=
    (levelBase_succ E (2*D) K (h+1)).symm
  rw [hEnd] at hmProducts
  have hBump (r : ℕ) (hr : r≠3112) :
      (countedLoopBump final 3112 3108 (address k 5)).indices r=final.indices r := by
    simp [countedLoopBump,Function.update_of_ne hr]
  have hTrace : execute (rootProgram k) (3+(3*M+6)+16+tp+10) s=some final := by
    rw [execute_add,execute_add,execute_add,execute_add,heHalf,Option.bind_some,heQuotient,Option.bind_some,
      heArgs,Option.bind_some,heProducts,Option.bind_some,heAdvance]
  refine ⟨3+(3*M+6)+16+tp+10,final,hTrace,rfl,by dsimp only [bodyClock,M,P] at *;omega,
    increment_fetch k,hCounter,hFixed.depth,hFixed.one,?_⟩
  refine {
    fixed := FixedData.transfer k m K source weightsSource B final _ hFixed (by
      intro r hr;exact hBump r (by simp [fixedSlots] at hr;omega))
    level := ?_
    nodes := (hBump 3113 (by decide)).trans (hFinalNodes.trans hCount)
    capacity := (hBump 3114 (by decide)).trans (hFinalP.trans hProductsNextP)
    productCursor := (hBump 3115 (by decide)).trans (hFinalProduct.trans hProductsNextProduct)
    weightedCursor := (hBump 3116 (by decide)).trans hFinalW
    productStride := (hBump 3117 (by decide)).trans (hFinalPStride.trans hProductsNextPStride)
    weightedStride := (hBump 3118 (by decide)).trans (hFinalWStride.trans hProductsNextWStride)
    nextWeightedCursor := (hBump 3120 (by decide)).trans hFinalNext'
    productCoefficients := ?_
    weightedCoefficients := ?_
    memory := ?_
    indices := ?_
    registers := ?_ }
  · simp [countedLoopBump,hCounter,hFixed.one]
  · intro a ha i hi c hc
    change readComplex final.memory _ c=_
    rw [setup_memory]
    exact (NLAFFTClientPolynomialProductTreeRootInvariant.previous_level_preserved s.memory products.memory B D K K a i hD ha hi
      (by intro z hz;change z<E at hz;exact hmProducts z (Or.inl (lt_of_lt_of_le hz hEOut))) c hc).trans
        (hInv.productCoefficients a ha i hi c hc)
  · intro a ha i hi c hc
    change readComplex final.memory _ c=_
    rw [setup_memory]
    by_cases hOld : a≤h
    · exact (NLAFFTClientPolynomialProductTreeRootInvariant.previous_level_preserved s.memory products.memory E (2*D) K h a i
        (by omega) hOld hi (by intro z hz;exact hmProducts z (Or.inl hz)) c hc).trans
          (hInv.weightedCoefficients a hOld i hi c hc)
    · have haNext : a=h+1 := by omega
      subst a
      exact hRows i hi c hc
  · intro z hz
    change final.memory z=initial.memory z
    rw [setup_memory]
    change z<B ∨ levelBase E (2*D) K (h+2)≤z at hz
    have hMon := levelBase_monotone E (2*D) K (show h+1≤h+2 by omega)
    have hOutside : z<levelBase E (2*D) K (h+1) ∨ levelBase E (2*D) K (h+2)≤z := by
      rcases hz with hz|hz
      · exact Or.inl (lt_of_lt_of_le hz (hEBase.trans hEOut))
      · exact Or.inr hz
    exact (hmProducts z hOutside).trans (hInv.memory z (by
      change z<B ∨ levelBase E (2*D) K (h+1)≤z
      omega))
  · intro r hr
    exact (hBump r (by omega)).trans
      ((setup_index k 10 11 r advanceAssignments products (by simp [advanceAssignments,NLANaturalIndexCode.destination];omega)).trans
        ((hiProducts r (by omega)).trans
          ((hArgHigh r (by omega) (by omega) (by omega) (by omega) (by omega)).trans (hInv.indices r hr))))
  · intro r hr
    change final.registers r=initial.registers r
    exact (congrFun (setup_registers k 10 11 advanceAssignments products) r).trans
      ((hrProducts r hr).trans ((congrFun (setup_registers k 8 9 parentAssignments quotient) r).trans
        ((congrFun hrQuotient r).trans ((congrFun (setup_registers k 6 7 halfAssignments s) r).trans (hInv.registers r hr)))))

end NLAFFTClientPolynomialWeightedTreeBody
