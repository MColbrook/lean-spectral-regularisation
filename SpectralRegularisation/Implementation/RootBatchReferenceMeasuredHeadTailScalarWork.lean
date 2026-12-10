module

public import SpectralRegularisation.Implementation.RootBatchReferenceQuadraticFromTargetWordsWork
public import SpectralRegularisation.Implementation.RootBatchEmbedTrueMomentSourceWork
public import SpectralRegularisation.Implementation.RootBatchMomentNormComparisonWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 23000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLALocalIterationMixedMomentContraction NLALocalIterationMixedMomentExecutionData
  NLARootBatch.MomentEmbed NLARootBatch.MomentConstruction NLAResolventVectorAccuracy
theorem offset_word {mem:ℕ→ℝ}(p shift j:ℕ):
    NLAPolynomialDegree.readComplex mem (p+2*shift) j=NLAPolynomialDegree.readComplex mem p (shift+j):=by
  unfold NLAPolynomialDegree.readComplex
  simp only [Nat.mul_add,Nat.add_assoc]
theorem target_major_row_form (m i C G:ℕ)(mem:ℕ→ℝ):
    rowForm m C G i mem=quadraticForm (tailBankMatrix (v:=m) mem (G+2*(i*(m*m)))) (tailBankWeights mem (C+2*(i*m))):=by
  classical
  unfold rowForm quadraticForm tailBankWeights tailBankMatrix
  simp only [offset_word]
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro l _
  rw [Nat.mul_comm m i,Nat.mul_comm (m*m) i,Nat.mul_comm m j.val,Nat.add_assoc]
theorem norm_with_head_comparison (H A B a b ε:ℝ)(hH:0≤H)(pa:0≤a)(pb:0≤b)(pA:0≤A)(pB:0≤B)
    (sa:A^2=H+a^2)(sb:B^2=H+b^2)(dist:|a-b|≤ε):|A-B|≤ε:=by
  have e0:0≤ε:=(abs_nonneg _).trans dist
  have ca:a≤A:=by nlinarith
  have cb:b≤B:=by nlinarith
  have e:=abs_le.mp dist
  have x:a≤b+ε:=by linarith
  have y:b≤a+ε:=by linarith
  have sqx:a^2≤(b+ε)^2:=by gcongr
  have sqy:b^2≤(a+ε)^2:=by gcongr
  have one:A≤B+ε:=by nlinarith [mul_nonneg (sub_nonneg.mpr cb) e0]
  have two:B≤A+ε:=by nlinarith [mul_nonneg (sub_nonneg.mpr ca) e0]
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem measured_head_and_tail_scalar (H exactTail approxTail physical P tailValue:ℝ)
    (hH:0≤H)(ht:0≤exactTail)(ha:0≤approxTail)(hf:0≤physical)(positive:0≤P)
    (split:physical^2=H+exactTail^2)(qr:|physical-P|≤P/10000)
    (tail:|exactTail-approxTail|≤P/1000)(moment:|tailValue-approxTail^2|≤P^2/1000):
    squaredNormEstimate (H+tailValue) P:=by
  let V:=Real.sqrt (H+approxTail^2)
  have vp:0≤V:=Real.sqrt_nonneg _
  have square:V^2=H+approxTail^2:=Real.sq_sqrt (by positivity)
  have bound:=norm_with_head_comparison H physical V exactTail approxTail (P/1000) hH ht ha hf vp split square tail
  apply squared_estimate_of_norm_comparison P V (H+tailValue) positive vp
  · rw [abs_le] at bound qr ⊢
    constructor <;>linarith
  · have eq:H+tailValue-V^2=tailValue-approxTail^2:=by rw [square];ring
    rw [eq];exact moment
end NLARootBatch.MomentGeometry
end
