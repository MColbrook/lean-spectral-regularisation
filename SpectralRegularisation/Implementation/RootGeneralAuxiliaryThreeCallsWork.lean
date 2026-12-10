module

public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryWordsWork
public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryCallWork

@[expose] public section

/-! Three concrete port assignments implement U, Y*U and L*(Y*U).
The disjoint source and query nodes come from the accuracy estimate.
Each call reads the previous result from a physical two-word array. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralAuxiliaryLayout
open Matrix DeterministicSpectralRegularisation NLARootGeneralAuxiliaryProduct
  NLAFFTClientCauchyDenseCanonicalData NLAStructuredCorrection NLAAuxiliaryCauchyNodes
  NLAFFTClientStoredCandidatePrefix NLARootGeneralCandidate

theorem upper_call {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    {g : Layout} {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ}
    {G : Matrix (Fin g.r) (Fin g.n) ℂ} (s : MachineState) (pc : s.pc=0)
    (book : Book g s) (live : Live g) (words : Words g l z Q G s) (guards : Guards l z) :
    ∃ ticks f, Called upperPorts scheme g.n 1 g.n g.identity g.cauchy g.coordinates
        (cauchyArray z (shiftedNodes 12)) s f ticks ∧
      rawMatrix f.memory g.cauchy g.n g.n=cauchyArray z (shiftedNodes 12) := by
  have apart (i j : Fin g.n) : z i≠shiftedNodes 12 j :=
    (shiftedNodes_apart_of_norm_bound 12 3 (by norm_num) (by norm_num) _ (guards.queryNorm i) j).symm
  obtain ⟨t,f,h⟩:=call_correct upperPorts scheme hq s pc (upper_args book) (product_spans live).1
    z (shiftedNodes 12) words.query words.rightNodes guards.querySimple (shiftedNodes_injective 12) apart
    (cauchyArray z (shiftedNodes 12)) (by rw [words.columnOnes,words.rowOnes]; exact cauchyArray_displacement _ _ apart)
  exact ⟨t,f,h,by rw [h.product,words.identity,Matrix.mul_one]⟩

theorem middle_call {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    {g : Layout} {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ}
    {G : Matrix (Fin g.r) (Fin g.n) ℂ} (s : MachineState) (pc : s.pc=0)
    (book : Book g s) (live : Live g) (words : Words g l z Q G s) (guards : Guards l z)
    (upper : rawMatrix s.memory g.cauchy g.n g.n=cauchyArray z (shiftedNodes 12)) :
    ∃ ticks f, Called middlePorts scheme g.n g.r g.n g.cauchy g.coordinates g.auxiliary
        (coordinates l z Q G) s f ticks ∧ rawMatrix f.memory g.coordinates g.n g.n=
        coordinates l z Q G*cauchyArray z (shiftedNodes 12) := by
  obtain ⟨t,f,h⟩:=call_correct middlePorts scheme hq s pc (middle_args book) (product_spans live).2.1
    l z words.lambda words.query guards.oldSimple guards.querySimple (fun i j=>(guards.apart i j).symm)
    (coordinates l z Q G) (by rw [words.negative,words.generator,Matrix.neg_mul];exact coordinates_displacement _ _ _ _ guards.apart)
  exact ⟨t,f,h,by rw [h.product,upper]⟩

theorem lower_call {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    {g : Layout} {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ}
    {G : Matrix (Fin g.r) (Fin g.n) ℂ} (s : MachineState) (pc : s.pc=0)
    (book : Book g s) (live : Live g) (words : Words g l z Q G s) (guards : Guards l z)
    (middle : rawMatrix s.memory g.coordinates g.n g.n=coordinates l z Q G*cauchyArray z (shiftedNodes 12)) :
    ∃ ticks f, Called lowerPorts scheme g.n 1 g.n g.coordinates g.auxiliary g.endPtr
        (cauchyArray (shiftedNodes 8) l) s f ticks ∧ rawMatrix f.memory g.auxiliary g.n g.n=
        cauchyArray (shiftedNodes 8) l*coordinates l z Q G*cauchyArray z (shiftedNodes 12) := by
  have apart (i j : Fin g.n) : shiftedNodes 8 i≠l j :=
    shiftedNodes_apart_of_norm_bound 8 2 (by norm_num) (by norm_num) _ (guards.referenceNorm j) i
  obtain ⟨t,f,h⟩:=call_correct lowerPorts scheme hq s pc (lower_args book) (product_spans live).2.2
    (shiftedNodes 8) l words.leftNodes words.lambda (shiftedNodes_injective 8) guards.oldSimple apart
    (cauchyArray (shiftedNodes 8) l) (by rw [words.columnOnes,words.rowOnes];exact cauchyArray_displacement _ _ apart)
  exact ⟨t,f,h,by rw [h.product,middle,Matrix.mul_assoc]⟩

end NLARootGeneralAuxiliaryLayout
end
