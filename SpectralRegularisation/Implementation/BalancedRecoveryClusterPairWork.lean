module

public import SpectralRegularisation.Implementation.BalancedRecoveryClusterExecutionWork
public import SpectralRegularisation.Implementation.BalancedRecoveryQuotientExecutionWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStrictResidualWork
public import SpectralRegularisation.Implementation.BalancedRecoveryClusterErrorWork

@[expose] public section

/-! Executed cluster factor and genuine monic quotient, with the strict residual
identified from finite root occurrences. No prepared factor or quotient is input. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryClusterPair
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABalancedRecoveryAffineCache NLABalancedRecoveryStageSequence
  NLABrentKungTraceFunctional NLAPolynomialCoefficientL1

def pairProgram (radix : ℕ) : Program :=
  sequenceProgram (NLABalancedRecoveryClusterExecution.clusterProgram radix)
    (NLABalancedRecoveryQuotientProgram.quotientProgram radix)

theorem cluster_pair_quality (bits m k : ℕ) (hk : k ≤ m)
    (a : Fin k→ℂ) (b : Fin (m-k)→ℂ)
    (ha : ∀ i,‖a i‖ ≤ 1) (hb : ∀ i,‖b i‖ ≤ 1)
    (c : ℂ) (hc : ‖c‖ ≤ 2)
    (hClose : ∀ i,‖a i-c‖ ≤ (1/2:ℝ)^(bits+20*m+20)/2) :
    let q:ℂ[X]:=(X-C c)^k
    let p:=rootPolynomial a*rootPolynomial b
    let Q:=p /ₘ q
    q.Monic ∧ q.natDegree=k ∧ Q.Monic ∧ Q.natDegree=m-k ∧
      (∀ z,q.IsRoot z → ‖z‖<2) ∧ (∀ z,Q.IsRoot z → ‖z‖<2) ∧
      coeffNorm (p-q*Q)<(1/2:ℝ)^(bits+3) := by
  have hq:=NLABalancedRecoveryClusterError.cluster_monic_degree k c
  have hError:=NLABalancedRecoveryClusterError.cluster_factor_error bits m k hk a ha c hc hClose
  exact ⟨hq.1,hq.2,NLABalancedRecoveryStrictResidual.actual_quotient_pair_quality
    bits m k (m-k) (by omega) a b ha hb _ hq.1 hq.2 hError⟩

theorem pairProgram_correct (radix m k psrc B : ℕ) (hRadix : 2 ≤ radix) (hk : k ≤ m)
    (p : ℂ[X]) (hp : p.Monic) (hdp : p.natDegree=m)
    (hpBefore : psrc+2*(m+1) ≤ B) (c : ℂ)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 32000=m)
    (hK : s.indices 32009=k) (hP : s.indices 33302=psrc)
    (hSource : s.indices 32002=psrc) (hB : s.indices 32003=B) (hC : centre s=c)
    (hPW : ∀ i<m+1,readComplex s.memory psrc i=p.coeff i) :
    ∃ ticks final,execute (pairProgram radix) ticks s=some final ∧ Halted (pairProgram radix) final ∧
      ticks ≤ NLARootCirclePreparationExecution.preparationClock radix k+8*(k+1)+48+
        NLABalancedRecoveryQuotientProgram.rootClock radix m k ∧
      final.indices 0=k ∧ final.indices 16=B+2*(k+1) ∧
      final.indices 32040=final.indices 16 ∧ final.indices 32041=final.indices 17 ∧
      final.indices 32042=k+1 ∧ final.indices 32043=m-k+1 ∧
      final.indices 32044=final.indices 18 ∧ final.indices 32003=final.indices 18 ∧
      final.indices 32000=m ∧ final.indices 32009=k ∧ final.indices 32002=psrc ∧
      (∀ i<k+1,readComplex final.memory (final.indices 16) i=((X-C c)^k).coeff i) ∧
      (∀ i<m-k+1,readComplex final.memory (final.indices 17) i=(p /ₘ ((X-C c)^k)).coeff i) ∧
      (p /ₘ ((X-C c)^k)).Monic ∧ (p /ₘ ((X-C c)^k)).natDegree=m-k ∧
      centre final=c ∧
      (∀ x,x<B ∨ final.indices 18 ≤ x → final.memory x=s.memory x) ∧
      (∀ i,3610 ≤ i → i∉NLABalancedRecoveryMonomialProgram.privateIndices →
        i∉NLABalancedRecoveryBackProgram.privateIndices →
        i∉NLABalancedRecoveryQuotientProgram.privateIndices → final.indices i=s.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨tc,u,hCRun,hCHalt,hCClock,hUM,hUS,hUK,hUOut,hUFront,hUB,hUW,hq,hqd,hUC,hUMem,hUIdx,hUReal⟩:=
    NLABalancedRecoveryClusterExecution.clusterProgram_correct radix m psrc k B hRadix c s hpc hM hSource hK hB hC
  let A:=NLARootCirclePreparationProgram.workspaceEnd radix k (B+2*(k+1))
  have hBA : B ≤ A := by dsimp [A,NLARootCirclePreparationProgram.workspaceEnd];omega
  have hqBefore : B+2*(k+1)+2*(k+1) ≤ A := by
    dsimp [A,NLARootCirclePreparationProgram.workspaceEnd]
    have hMul : 2*(k+1) ≤ (10+67*radix)*(k+1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hUP : u.indices 33302=psrc := (hUIdx 33302 (by decide) (by decide) (by decide)).trans hP
  have hUPW : ∀ i<m+1,readComplex u.memory psrc i=p.coeff i := by
    intro i hi;unfold readComplex
    rw [hUMem (psrc+2*i) (Or.inl (by omega)),hUMem (psrc+2*i+1) (Or.inl (by omega))]
    exact hPW i hi
  obtain ⟨tq,v,hQRun,hQHalt,hQClock,hQ0,hQ16,hQ17,hQ18,hQ40,hQ41,hQ42,hQ43,hQ44,hQ03,hQMonic,hQDegree,hQF,hQG,hQMem,hQIdx,hQReal⟩:=
    NLABalancedRecoveryQuotientExecution.quotientProgram_correct radix m k psrc (B+2*(k+1)) A hRadix hk
      p ((X-C c)^k) hp hdp hq hqd (hpBefore.trans hBA) hqBefore
      {u with pc:=0} rfl hUM hUK hUP hUOut hUFront hUPW
      (by intro i hi;rw [←hUOut];exact hUW i hi)
  have hRun:=execute_sequence (NLABalancedRecoveryClusterExecution.clusterProgram radix)
    (NLABalancedRecoveryQuotientProgram.quotientProgram radix) s u v tc tq hCRun hCHalt hQRun
  let final:=relocateState (NLABalancedRecoveryClusterExecution.clusterProgram radix).length v
  have hHalt:=halted_sequence (NLABalancedRecoveryClusterExecution.clusterProgram radix)
    (NLABalancedRecoveryQuotientProgram.quotientProgram radix) v hQHalt
  have hEnd : A ≤ v.indices 18 := by
    rw [hQ18];unfold NLABalancedRecoveryQuotientProgram.workspaceEnd NLABalancedRecoveryQuotientProgram.workBase
    omega
  refine ⟨tc+1+tq,final,hRun,hHalt,by omega,hQ0,hQ16,?_,hQ41,hQ42,hQ43,hQ44,hQ03,?_,?_,?_,?_,hQG,hQMonic,hQDegree,?_,?_,?_,?_⟩
  · exact hQ40.trans hQ16.symm
  · exact (hQIdx 32000 (by decide) (by decide)).trans hUM
  · exact (hQIdx 32009 (by decide) (by decide)).trans hUK
  · exact (hQIdx 32002 (by decide) (by decide)).trans hUS
  · intro i hi;change readComplex v.memory (v.indices 16) i=_;rw [hQ16];exact hQF i hi
  · change (⟨v.registers 6100,v.registers 6101⟩:ℂ)=c
    rw [hQReal 6100 (by decide),hQReal 6101 (by decide)];exact hUC
  · intro x hx;change v.memory x=s.memory x
    change x<B ∨ v.indices 18 ≤ x at hx
    rw [hQMem x (by rw [←hQ18];exact Or.imp_left (fun h=>lt_of_lt_of_le h hBA) hx)]
    exact hUMem x (by rw [hUFront];omega)
  · intro i hi hnM hnB hnQ;change v.indices i=s.indices i
    rw [hQIdx i (by omega) hnQ,hUIdx i hi hnM hnB]
  · intro i hi;change v.registers i=s.registers i
    rw [hQReal i (by omega),hUReal i hi]

end NLABalancedRecoveryClusterPair
end
