module

public import SpectralRegularisation.Implementation.RootBatchExecutedTaxicabCountWork
public import SpectralRegularisation.Implementation.RootBatchScoreNormalizationWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLABalancedRecoveryStageSequence NLAPolynomialDegree
open scoped Matrix.Norms.L2Operator

def normalizedCountProgram : Program := sequenceProgram Normalize.normalizeProgram fastCountProgram

theorem computed_pairing_den (a : MachineState) (j : ℕ) :
    Normalize.inputDen a j=‖NLAPolynomialDegree.readComplex a.memory (a.indices 17) j‖^2 := by
  rw [Complex.sq_norm]
  rfl

/-- Count using the actual quotient and the threshold computed from the radius.
Inputs contain ordinary complex pairings and unnormalized squared norms. -/
theorem fast_count_from_estimates {n r s : ℕ} (D : SourceData n r s) (z : Fin n → ℂ)
    (pick : Selected D z) (near : ∀ i, ‖z i-D.μ i‖≤D.H⁻¹^(60*n)) (inj : Function.Injective z)
    (a : MachineState) (pc : a.pc=0) (dim : a.indices 0=n) (radius : 0 < a.registers 106180)
    (nodes : a.indices 113707+2*n≤a.indices 31) (aspan : a.indices 15+2*n≤a.indices 31)
    (bspan : a.indices 16+2*n≤a.indices 31) (span : a.indices 17+2*n≤a.indices 31)
    (words : ∀ i : Fin n, NLAPolynomialDegree.readComplex a.memory (a.indices 113707) i.val=z i)
    (pairs : ∀ i : Fin n, NLAPolynomialDegree.readComplex a.memory (a.indices 17) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i))
    (U V : Fin n → ℝ)
    (alpha : ∀ i : Fin n, a.memory (a.indices 15+2*i.val)=U i)
    (beta : ∀ i : Fin n, a.memory (a.indices 16+2*i.val)=V i)
    (right : ∀ i, squaredNormEstimate (U i) ‖sourceRight D (z i) (pick.rc i)‖)
    (left : ∀ i, squaredNormEstimate (V i) ‖sourceLeft D (z i) (pick.lr i)‖) :
    let M:=(2:ℝ)^20*(n:ℝ)/a.registers 106180
    ∃ (t u : ℕ) (b f : MachineState),execute Normalize.normalizeProgram t a=some b ∧ Normalize.Ready a b ∧
      execute normalizedCountProgram (t+1+u) a=some f ∧ Halted normalizedCountProgram f ∧
      t≤15*n+17 ∧ u≤5017*(n+1)*(Nat.clog 2 (n+1)+1) ∧ f.indices 31=a.indices 31+132*n ∧
      f.indices 114013=(markedLabels (estimatedRatio D z pick U V b) M).length ∧
      ∀ i : Fin n, let x:=estimatedRatio D z pick U V b i
        NLAPolynomialDegree.readComplex f.memory (f.indices 114011) i.val=((x^2:ℝ):ℂ) ∧ trueRatio D i/4≤x ∧ x≤4*trueRatio D i := by
  intro M
  have den (i : Fin n) : Normalize.inputDen a i.val=‖sourcePairing D (z i) (pick.rc i) (pick.lr i)‖^2:=by
    rw [computed_pairing_den,pairs i]
  have nz (j : ℕ) (hj : j < a.indices 0) : Normalize.inputDen a j≠0:=by
    let i : Fin n:=⟨j,dim ▸ hj⟩
    have pos:=(approximate_taxicab_score D z pick near inj a.memory (a.indices 113707) words i (U i) (V i) (right i) (left i)).2.1
    exact (den i).trans_ne (pow_pos pos 2).ne'
  obtain ⟨t,b,et,ht,ct,h⟩:=Normalize.normalize_correct a pc radius.ne' (dim ▸ aspan) (dim ▸ span) nz
  let c:={b with pc:=0}
  have bn : c.indices 0=n:=h.dim.trans dim
  have grow : b.indices 31=a.indices 31+2*n:=by rw [h.frontier,dim]
  have thr : c.registers 114001=4*M:=by
    change b.registers 114001=_
    rw [h.threshold,dim]
    dsimp only [M];ring
  have node (i : Fin n) : NLAPolynomialDegree.readComplex c.memory (c.indices 114001) i.val=z i:=by
    change NLAPolynomialDegree.readComplex b.memory (b.indices 114001) i.val=z i
    rw [h.query]
    exact (NLALocalIterationMixedMomentGeometry.complex_prefix a.memory b.memory (a.indices 31) _ _
      (fun x hx=>h.memory x (Or.inl hx)) (by have:=i.isLt; omega)).trans (words i)
  have aw (i : Fin n) : c.memory (c.indices 114002+2*i.val)=U i/‖sourcePairing D (z i) (pick.rc i) (pick.lr i)‖^2 := by
    change b.memory (b.indices 114002+2*i.val)=_
    rw [h.alphaTable,h.values _ (dim.symm ▸ i.isLt),Normalize.quotient,alpha i,den i]
  have bw (i : Fin n) : c.memory (c.indices 114003+2*i.val)=V i:=by
    change b.memory (b.indices 114003+2*i.val)=_
    rw [h.betaTable,h.memory _ (Or.inl (by have:=i.isLt;omega)),beta i]
  obtain ⟨u,last,eu,hu,cu,fr,_,count,vals,_⟩:=fast_count_from_normalized_words D z pick near inj U V c M
    (by dsimp only [M];positivity) rfl bn (by change b.indices 114001+2*n≤b.indices 31; rw [h.query,grow];omega)
    (by change b.indices 114002+2*n≤b.indices 31;rw [h.alphaTable,grow])
    (by change b.indices 114003+2*n≤b.indices 31;rw [h.betaTable,grow];omega) thr node aw bw right left
  change last.indices 31=b.indices 31+130*n at fr
  exact ⟨t,u,b,_,et,h,execute_sequence _ _ _ _ _ _ _ et ht eu,halted_sequence _ _ _ hu,dim ▸ ct,cu,
    (by omega : last.indices 31=a.indices 31+132*n),count,vals⟩
end NLARootBatch
end
