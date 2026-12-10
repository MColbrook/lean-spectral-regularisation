module

public import SpectralRegularisation.Implementation.RootGeneralInverseLayoutWork
public import SpectralRegularisation.Implementation.RootGeneralInverseNegativeOnesWork
public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryThreeCallsWork

@[expose] public section

/-! The two rank-one FFT multiplications in the recovery of Y⁻¹. The
first call multiplies the stored K by U on the left. After an ordinary
transpose the second call applies Lᵀ. Each input and both outputs are
read from the machine's complex-word arrays. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralInverse
open Matrix DeterministicSpectralRegularisation NLARootGeneralAuxiliaryLayout
  NLARootGeneralAuxiliaryProduct NLAAuxiliaryCauchyNodes NLAStructuredCorrection
  NLAFFTClientCauchyDenseCanonicalData

theorem recovery_spans {g : Layout} {anchor : ℕ} (live : Live g) (ha : g.endPtr ≤ anchor) :
    NLACauchyDenseDomain.SourcesBefore g.n 1 g.n g.query g.right g.ones g.ones
      g.auxiliary (ukAddr g.n anchor) (firstTransposeAddr g.n anchor) ∧
    NLACauchyDenseDomain.SourcesBefore g.n 1 g.n g.lambda g.front anchor g.ones
      (firstTransposeAddr g.n anchor) (leftProductAddr g.n anchor) (coordinateInverseAddr g.n anchor) := by
  rcases live with ⟨hl,hz,hq,hg⟩
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩ <;>
    simp only [Layout.endPtr,Layout.auxiliary,Layout.coordinates,Layout.cauchy,Layout.spare,Layout.identity,
      Layout.negative,Layout.ones,Layout.right,coordinateInverseAddr,leftProductAddr,firstTransposeAddr,ukAddr,
      Nat.mul_one,Nat.one_mul] at ha ⊢ <;> omega

theorem recover_upper_call {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    {g : Layout} {anchor : ℕ} {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ}
    {G : Matrix (Fin g.r) (Fin g.n) ℂ} (s : MachineState) (pc : s.pc=0)
    (h : RecoveryBook g anchor s) (live : Live g) (ha : g.endPtr ≤ anchor)
    (words : Words g l z Q G s) (guards : Guards l z) :
    ∃ ticks f, Called upperInversePorts scheme g.n 1 g.n g.auxiliary
      (ukAddr g.n anchor) (firstTransposeAddr g.n anchor) (cauchyArray z (shiftedNodes 12)) s f ticks := by
  have args : Args g.n 1 g.n g.query g.right g.ones g.ones g.auxiliary
      (ukAddr g.n anchor) (firstTransposeAddr g.n anchor) (NLANaturalIndexCode.run (argCode upperInversePorts) s) := by
    simpa only [upperInversePorts,h.toBook.order,h.toBook.one,h.toBook.query,h.toBook.right,h.toBook.ones,
      h.toBook.auxiliary,h.uk,h.firstTranspose] using arg_values upperInversePorts s
  have apart (i j : Fin g.n) : z i≠shiftedNodes 12 j :=
    (shiftedNodes_apart_of_norm_bound 12 3 (by norm_num) (by norm_num) _ (guards.queryNorm i) j).symm
  exact call_correct upperInversePorts scheme hq s pc args (recovery_spans live ha).1
    z (shiftedNodes 12) words.query words.rightNodes guards.querySimple (shiftedNodes_injective 12) apart
    _ (by rw [words.columnOnes,words.rowOnes];exact cauchyArray_displacement _ _ apart)

theorem recover_left_call {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    {g : Layout} {anchor : ℕ} {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ}
    {G : Matrix (Fin g.r) (Fin g.n) ℂ} (s : MachineState) (pc : s.pc=0)
    (h : RecoveryBook g anchor s) (live : Live g) (ha : g.endPtr ≤ anchor)
    (words : Words g l z Q G s) (guards : Guards l z)
    (negative : rawMatrix s.memory anchor g.n 1= -onesColumn g.n) :
    ∃ ticks f, Called transposedLeftPorts scheme g.n 1 g.n (firstTransposeAddr g.n anchor)
      (leftProductAddr g.n anchor) (coordinateInverseAddr g.n anchor) (cauchyArray (shiftedNodes 8) l).transpose s f ticks := by
  have args : Args g.n 1 g.n g.lambda g.front anchor g.ones (firstTransposeAddr g.n anchor)
      (leftProductAddr g.n anchor) (coordinateInverseAddr g.n anchor) (NLANaturalIndexCode.run (argCode transposedLeftPorts) s) := by
    simpa only [transposedLeftPorts,h.toBook.order,h.toBook.one,h.toBook.lambda,h.toBook.front,h.anchor,
      h.toBook.ones,h.firstTranspose,h.leftProduct,h.coordinateInverse] using arg_values transposedLeftPorts s
  have apart (i j : Fin g.n) : shiftedNodes 8 i≠l j :=
    shiftedNodes_apart_of_norm_bound 8 2 (by norm_num) (by norm_num) _ (guards.referenceNorm j) i
  exact call_correct transposedLeftPorts scheme hq s pc args (recovery_spans live ha).2
    l (shiftedNodes 8) words.lambda words.leftNodes guards.oldSimple (shiftedNodes_injective 8)
    (fun i j=>(apart j i).symm) _ (by rw [negative,words.rowOnes];exact transposed_cauchy_displacement _ _ apart)

end NLARootGeneralInverse
end
