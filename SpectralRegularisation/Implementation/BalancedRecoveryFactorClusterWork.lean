module

public import SpectralRegularisation.Implementation.BalancedRecoveryFactorProgramWork

@[expose] public section

/-! SAME fixed factorProgram, ordinary cluster-tag input, complete strict output.
The root occurrence lists are proof-only factorizations of the original p;
there is no root array, prepared monomial, factor, quotient or trace input. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryFactorCluster
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABalancedRecoveryTaggedBranch NLABalancedRecoveryFactorProgram
  NLABalancedRecoveryFactorOutput NLABalancedRecoveryAffineCache
  NLABrentKungTraceFunctional

theorem factorProgram_cluster (radix power m bits k psrc B : ℕ) (hRadix : 2 ≤ radix) (hk : k ≤ m)
    (p : ℂ[X]) (hp : p.Monic) (hdp : p.natDegree=m)
    (a : Fin k→ℂ) (b : Fin (m-k)→ℂ) (hFactor : p=rootPolynomial a*rootPolynomial b)
    (ha : ∀ i,‖a i‖ ≤ 1) (hb : ∀ i,‖b i‖ ≤ 1)
    (c : ℂ) (hc : ‖c‖ ≤ 2)
    (hClose : ∀ i,‖a i-c‖ ≤ (1/2:ℝ)^(bits+20*m+20)/2)
    (hpBefore : psrc+2*(m+1) ≤ B)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 32000=m) (hK : s.indices 32009=k)
    (hBits : s.indices 32010=bits) (hSource : s.indices 32002=psrc) (hB : s.indices 32003=B)
    (hOriginal : s.indices 33302=psrc) (hTag : s.indices 32011=2) (hC : centre s=c)
    (hPW : ∀ i<m+1,readComplex s.memory psrc i=p.coeff i) :
    ∃ ticks final,execute (factorProgram radix power) ticks s=some final ∧
      Halted (factorProgram radix power) final ∧
      ticks ≤ NLARootCirclePreparationExecution.preparationClock radix k+8*(k+1)+56+
        NLABalancedRecoveryQuotientProgram.rootClock radix m k ∧
      Output m k bits 2 psrc B p ((X-C c)^k) c s final := by
  have im : (inputState s).indices 32000=m := (input_index_frame s _ (by decide)).trans hM
  have ik : (inputState s).indices 32009=k := (input_index_frame s _ (by decide)).trans hK
  have ip : (inputState s).indices 33302=psrc := (input_index_frame s _ (by decide)).trans hOriginal
  have isrc : (inputState s).indices 32002=psrc := (input_index_frame s _ (by decide)).trans hSource
  have ib : (inputState s).indices 32003=B := (input_index_frame s _ (by decide)).trans hB
  obtain ⟨t,u,hRun,hHalt,hClock,h0,h16,h40,h41,h42,h43,h44,h03,hm,hk',hs,hF,hG,hGMonic,hGDegree,hCentre,hMem,hIdx,hReal⟩:=
    NLABalancedRecoveryClusterPair.pairProgram_correct radix m k psrc B hRadix hk p hp hdp hpBefore c
      (inputState s) rfl im ik ip isrc ib hC hPW
  have protect (i : ℕ) (hi : 3610 ≤ i)
      (hnM : i∉NLABalancedRecoveryMonomialProgram.privateIndices)
      (hnB : i∉NLABalancedRecoveryBackProgram.privateIndices)
      (hnQ : i∉NLABalancedRecoveryQuotientProgram.privateIndices)
      (hnI : i∉[32013,32039,32014]) : u.indices i=s.indices i :=
    (hIdx i hi hnM hnB hnQ).trans (input_index_frame s i hnI)
  have hQuality:=NLABalancedRecoveryClusterPair.cluster_pair_quality bits m k hk a b ha hb c hc hClose
  dsimp only at hQuality
  rw [←hFactor] at hQuality
  obtain ⟨hq,hqd,hQ,hQd,hqRoots,hQRoots,hResidual⟩:=hQuality
  have core : Core m k bits 2 psrc B p ((X-C c)^k) c s u := by
    refine {
      count:=h0,degree_arg:=hm,factor_degree_arg:=hk'
      bits_arg:=(protect 32010 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hBits
      original_arg:=(protect 33302 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hOriginal
      cached_tag:=?_,inner_arg:=h40,outer_arg:=h41,inner_count:=h42,outer_count:=h43
      frontier_arg:=h44,arena_arg:=h03,inner_monic:=hq,inner_degree:=hqd
      outer_monic:=hQ,outer_degree:=hQd,inner_words:=hF,outer_words:=hG
      inner_roots:=hqRoots,outer_roots:=hQRoots,residual:=hResidual,centre:=hCentre
      memory_frame:=hMem,parent_frame:=?_,index_frame:=?_,real_frame:=hReal }
    · exact (hIdx 32039 (by decide) (by decide) (by decide) (by decide)).trans
        (by simpa [inputState] using hTag)
    · intro i hi
      simp [parentIndices] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact protect _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · intro i hi
      apply protect i (by omega)
      · simp only [NLABalancedRecoveryMonomialProgram.privateIndices,List.mem_cons,List.not_mem_nil,or_false,not_or];omega
      · simp only [NLABalancedRecoveryBackProgram.privateIndices,NLARootCirclePreparationData.indexScratch,
          List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or];omega
      · simp only [NLABalancedRecoveryQuotientProgram.privateIndices,List.mem_cons,List.not_mem_nil,or_false,not_or];omega
      · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];omega
  obtain ⟨v,hVRun,hVHalt,hOutput⟩:=finalize_selected
    (NLABalancedRecoveryRawCircle.rawProgram radix power) (NLABalancedRecoveryClusterPair.pairProgram radix)
    (NLABalancedRecoveryClusterPair.pairProgram radix) m k bits 2 psrc B t p ((X-C c)^k) c s u hpc
    (Or.inr ⟨hTag,rfl⟩) hRun hHalt core
  exact ⟨t+8,v,hVRun,hVHalt,by omega,hOutput⟩

end NLABalancedRecoveryFactorCluster
end
