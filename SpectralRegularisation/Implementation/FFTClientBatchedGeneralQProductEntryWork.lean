module

/- Attributed source port of BatchedGeneralQProductEntryWork; original pinned source SHA256 9ca31838000a9e9c643c2d330b9f2624d70415de7a288fc31f5ca8b0684baf97. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQPreparationSetupWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQPreparationAlgebraWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQProductEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedGeneralQPreparationData NLAFFTClientBatchedGeneralQPreparationSetup NLAFFTClientBatchedGeneralQPreparationAlgebra
open NLAPolynomialDegree
variable {q R : ℕ}

def productEntry (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program:=
  sequenceProgram (program productAssignments) (NLAFFTClientBatchedScalarColumnProductExecution.program K scheme)

theorem productEntry_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
    (n width qsource vsource base : ℕ) (Q : Polynomial ℂ) (initial : ℕ → ℝ)
    (s : MachineState) (hpc : s.pc=0) (hc : Cached n width qsource vsource base s)
    (hV : NLAFFTClientBatchedRowReverseData.Reversed initial s.memory vsource base width n)
    (hInverse : ∀ i<n,readComplex s.memory (inversePaddedBase n width base) i=
      (NLANewtonDivisionAlgebra.inverseAt Q.reverse (n-1)).coeff i) :
    ∃ ticks t,execute (productEntry K scheme) ticks s=some t ∧ Halted (productEntry K scheme) t ∧
      ticks ≤ NLAFFTClientBatchedScalarColumnProductExecution.clock K q R (productLayout n width base)+9 ∧
      Cached n width qsource vsource base t ∧
      t.indices 15=preparedBase n width base ∧ t.indices 16=preparedBase n width base+2*(width*(n-1)) ∧
      (∀ row<width,∀ k<n-1,readComplex t.memory (preparedBase n width base) (row*(n-1)+k)=
        (preparedPolynomial n vsource Q initial row).coeff k) ∧
      (∀ z,(z<preparedBase n width base ∨ preparedBase n width base+2*(width*(n-1)) ≤ z) →
        (z<matrixArena n width base ∨ NLAFFTClientPolynomialTallSkinnyInnerLoop.arenaEnd K q R
          (NLAFFTClientBatchedScalarColumnProductData.gridLayout (productLayout n width base)) ≤ z) →
            t.memory z=s.memory z) ∧
      (∀ i,28430 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run productAssignments s
  obtain ⟨ea,ha,_pa⟩:=program_correct productAssignments s hpc
  have ia:=product_values n width qsource vsource base s hc
  rcases product_domain n width base with ⟨hKeep,hLeft,hRight,hBefore,hLI,hRI⟩
  have ia0 : NLAFFTClientBatchedScalarColumnProductData.Inputs (productLayout n width base) {a with pc:=0}:=
    ⟨ia.rows_eq,ia.inner_eq,ia.count_eq,ia.keep_eq,ia.left_eq,ia.right_eq,ia.output_eq,ia.arena_eq⟩
  obtain ⟨tt,b,eb,hb,ct,_b0,_b2,b15,b16,ub,mb,ib,rb⟩:=
    NLAFFTClientBatchedScalarColumnProductExecution.program_correct K scheme hK hq (productLayout n width base)
      {a with pc:=0} rfl ia0 hKeep hLeft hRight hBefore hLI hRI
  have ca : Cached n width qsource vsource base a:=cached_transfer n width qsource vsource base s a hc
    (setting_high productAssignments (Or.inr (Or.inr rfl)) s)
  have cb : Cached n width qsource vsource base b:=cached_transfer n width qsource vsource base a b ca
    (fun i hi=>ib i (by omega))
  let t:=relocateState (program productAssignments).length b
  have he:=execute_sequence (program productAssignments) (NLAFFTClientBatchedScalarColumnProductExecution.program K scheme)
    s a b 8 tt (by simpa only [product_length] using ea) ha eb
  have ht : Halted (productEntry K scheme) t:=halted_sequence _ _ b hb
  have cb' : Cached n width qsource vsource base t:=
    cached_transfer n width qsource vsource base b t cb (fun _ _=>rfl)
  refine ⟨8+1+tt,t,he,ht,by omega,cb',b15,b16,?_,?_,?_,?_⟩
  · intro row hr k hk
    have h:=ub row hr k hk
    simp only [a,run_memory] at h
    simpa only [t,relocateState,productLayout] using h.trans (product_coeff n width vsource base row k Q initial s.memory hr hk hV hInverse)
  · intro z hz hs
    exact (mb z hz hs).trans (congrFun (run_memory productAssignments s) z)
  · intro i hi
    exact (ib i (by omega)).trans
      (setting_high productAssignments (Or.inr (Or.inr rfl)) s i (by omega))
  · intro i hi
    exact (rb i hi).trans (congrFun (run_reals productAssignments s) i)

end NLAFFTClientBatchedGeneralQProductEntry
