module

public import SpectralRegularisation.Implementation.RootBatchEstimatedTaxicabScoreWork
public import SpectralRegularisation.Implementation.RootBatchTaxicabCountProgramWork
public import SpectralRegularisation.Implementation.RootBatchMarkedListWork

@[expose] public section

/-! Execute the four sweeps and the linear score pass in sequence. The
input contract is the paired approximate norm tables after normalization,
the exact selected pairing, and the matched computed roots. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3500
namespace NLARootBatch
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate
  NLAResolventTrueVectors NLAResolventVectorAccuracy NLASpectralBounds
  NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator

def fastCountProgram : Program :=
  sequenceProgram NLAFastL1RawProgram.rawProgram NLARootBatchTaxicabCount.program

def estimatedRatio {n r s : ℕ} (D : SourceData n r s) (z : Fin n → ℂ) (pick : Selected D z)
    (U V : Fin n → ℝ) (a : MachineState) (i : Fin n) : ℝ :=
  Real.sqrt (U i) * Real.sqrt (V i) /
    (‖sourcePairing D (z i) (pick.rc i) (pick.lr i)‖ *
      NLAFastL1Nearest.gap n a.memory (a.indices 114001) i.val)

theorem fast_count_from_normalized_words {n r s : ℕ} (D : SourceData n r s) (z : Fin n → ℂ)
    (pick : Selected D z) (near : ∀ i, ‖z i - D.μ i‖ ≤ D.H⁻¹^(60*n)) (inj : Function.Injective z)
    (U V : Fin n → ℝ) (a : MachineState) (M : ℝ) (mpos : 0 ≤ M) (pc : a.pc=0) (dim : a.indices 0=n)
    (nodes : a.indices 114001+2*n ≤ a.indices 31)
    (ars : a.indices 114002+2*n ≤ a.indices 31) (bls : a.indices 114003+2*n ≤ a.indices 31)
    (threshold : a.registers 114001 = 4*M)
    (words : ∀ i : Fin n, NLAPolynomialDegree.readComplex a.memory (a.indices 114001) i.val = z i)
    (alpha : ∀ i : Fin n, a.memory (a.indices 114002+2*i.val) =
      U i / ‖sourcePairing D (z i) (pick.rc i) (pick.lr i)‖^2)
    (beta : ∀ i : Fin n, a.memory (a.indices 114003+2*i.val) = V i)
    (right : ∀ i, squaredNormEstimate (U i) ‖sourceRight D (z i) (pick.rc i)‖)
    (left : ∀ i, squaredNormEstimate (V i) ‖sourceLeft D (z i) (pick.lr i)‖) :
    ∃ t f, execute fastCountProgram t a = some f ∧ Halted fastCountProgram f ∧
      t ≤ 5017*(n+1)*(Nat.clog 2 (n+1)+1) ∧ f.indices 31 = a.indices 31+130*n ∧
      f.indices 114011+2*n = f.indices 31 ∧
      f.indices 114013 = (markedLabels (estimatedRatio D z pick U V a) M).length ∧
      (∀ i : Fin n, let value := estimatedRatio D z pick U V a i
        NLAPolynomialDegree.readComplex f.memory (f.indices 114011) i.val = ((value^2 : ℝ) : ℂ) ∧
        trueRatio D i / 4 ≤ value ∧ value ≤ 4*trueRatio D i) ∧
      (∀ x, x < a.indices 31 ∨ f.indices 31 ≤ x → f.memory x = a.memory x) ∧
      f.indices 107700 = a.indices 107700 ∧ f.registers 114001 = 4*M := by
  obtain ⟨t,b,run,halt,clock,base,frontier,gaps,frame,ports,regs⟩ :=
    NLAFastL1RawRoot.rawProgram_correct a pc (dim ▸ D.dimension) (dim ▸ nodes)
  rw [dim] at clock frontier gaps
  let c := {b with pc:=0}
  have cn : c.indices 0=n := (ports 0 (by decide) (by decide)).trans dim
  have ca : c.indices 114002=a.indices 114002 := ports _ (by decide) (by decide)
  have cb : c.indices 114003=a.indices 114003 := ports _ (by decide) (by decide)
  have ct : c.registers 114001=4*M := (regs _ (by decide)).trans threshold
  have approx (i : Fin n) := approximate_taxicab_score D z pick near inj a.memory (a.indices 114001)
    words i (U i) (V i) (right i) (left i)
  have live : NLARootBatchTaxicabCount.Inputs c := by
    refine ⟨?_,?_,?_,?_⟩
    · change c.indices 114002+2*c.indices 0 ≤ b.indices 31
      rw [ca,cn,frontier]; omega
    · change c.indices 114003+2*c.indices 0 ≤ b.indices 31
      rw [cb,cn,frontier]; omega
    · change b.indices 114300+c.indices 0 ≤ b.indices 31
      rw [base,cn,frontier]; omega
    · intro j hj
      let i : Fin n := ⟨j,cn ▸ hj⟩
      change b.memory (b.indices 114300+j)≠0
      rw [gaps j i.isLt]
      exact (approx i).1.ne'
  obtain ⟨u,last,ex,hx,uc,atBase,fr,count,sc,mem,ix,rr⟩ :=
    NLARootBatchTaxicabCount.count_program_correct c rfl live
  have vals (i : Fin n) : NLARootBatchTaxicabCount.scoreAt c i.val = (estimatedRatio D z pick U V a i)^2 := by
    unfold NLARootBatchTaxicabCount.scoreAt
    rw [ca,cb]
    change b.memory _ * b.memory _ / (b.memory (b.indices 114300+i.val))^2 = _
    have hi := i.isLt
    rw [frame _ (Or.inl (by omega)),frame _ (Or.inl (by omega)),alpha i,beta i,gaps i.val hi]
    exact (approx i).2.2.2.2
  have strict (i : Fin n) : (c.registers 114001^2 < NLARootBatchTaxicabCount.scoreAt c i.val) ↔
      4*M < estimatedRatio D z pick U V a i := by
    have d := (approx i).1
    have pair := (approx i).2.1
    have nonneg : 0 ≤ estimatedRatio D z pick U V a i :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (mul_nonneg pair.le d.le)
    rw [ct,vals]
    exact sq_lt_sq₀ (by positivity) nonneg
  have ident : (List.finRange n).map Fin.val=List.range n := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  rw [cn,←ident,List.filter_map,List.length_map] at count
  have cnt : last.indices 114013=(markedLabels (estimatedRatio D z pick U V a) M).length := by
    rw [count]
    unfold markedLabels
    congr 2
    funext i
    simp only [Function.comp_apply,propext (strict i)]
  have LF : last.indices 31 = a.indices 31+130*n := by
    change last.indices 31=b.indices 31+2*c.indices 0 at fr
    rw [cn,frontier] at fr
    omega
  refine ⟨t+1+u,_,execute_sequence _ _ _ _ _ _ _ run halt ex,halted_sequence _ _ _ hx,?_,LF,?_,cnt,?_,?_,?_,?_⟩
  · rw [cn] at uc
    have extra := Nat.mul_le_mul_left (17*(n+1)) (show 1 ≤ Nat.clog 2 (n+1)+1 by omega)
    nlinarith only [clock,uc,extra]
  · change last.indices 114011+2*n=last.indices 31
    rw [atBase,fr,cn]
  · intro i
    obtain ⟨real,imag⟩ := sc i.val (cn ▸ i.isLt)
    refine ⟨?_,(approx i).2.2.1,(approx i).2.2.2.1⟩
    apply Complex.ext
    · exact real.trans (vals i)
    · exact imag
  · intro x outside
    change x<a.indices 31 ∨ last.indices 31≤x at outside
    have upper : b.indices 31 ≤ last.indices 31 := by rw [fr]; change b.indices 31≤b.indices 31+_; omega
    have lower : a.indices 31 ≤ b.indices 31 := by omega
    exact (mem x (show x<c.indices 31 ∨ last.indices 31≤x by change x<b.indices 31 ∨ _; omega)).trans
      (frame x (show x<a.indices 31 ∨ b.indices 31≤x by omega))
  · exact (ix _ (by decide) (by unfold NLARootBatchTaxicabCount.protectedIndex; decide)).trans
      (ports _ (by decide) (by decide))
  · exact (rr _ (Or.inl (by decide))).trans ct

end NLARootBatch
end
